import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial

def sendovUnitDisc {A : Type} [CommCStarAlgebra A] [PartialOrder A]
    (a z : A) : Prop :=
  (z - a) * star (z - a) ≤ 1

noncomputable def sendovPolynomial {A : Type} [CommRing A] {n : ℕ} (a : Fin n → A) : A[X] :=
  ∏ j, (X - C (a j))

def wishpool_target_prop : Prop :=
  ∀ (A : Type) [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    Dense {z : A | IsUnit z} →
    ∀ (n : ℕ), n ≠ 1 → ∀ (a : Fin n → A),
      (∀ j, sendovUnitDisc 0 (a j)) →
      ∀ (b : Fin (n - 1) → A),
        (sendovPolynomial a).derivative = C (n : A) * sendovPolynomial b →
        (∀ k, sendovUnitDisc 0 (b k)) →
        (∀ k, ∃ w : Fin n → A, (∀ j, 0 ≤ w j) ∧
          (∑ j, w j) = 1 ∧ (∑ j, w j * a j) = b k) →
        ∀ j, ∃ z : A, (sendovPolynomial a).derivative.eval z = 0 ∧
          sendovUnitDisc (a j) z
