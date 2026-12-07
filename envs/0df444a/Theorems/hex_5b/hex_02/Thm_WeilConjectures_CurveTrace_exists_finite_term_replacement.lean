-- Prove2me | Theorems.hex_5b.hex_02.Thm_WeilConjectures_CurveTrace_exists_finite_term_replacement
-- name    : WeilConjectures.CurveTrace.exists_finite_term_replacement
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:00.330749+00:00
-- url     : https://prove2.me/theorems/5b02381b-0b86-5df2-8f76-2cb0fa36f32c
-- title:
--   Replacing one term of an injective complex by a finite one
-- statement:
--   Let $G$ be a finite group, $n\ne0$, $K$ a complex of injective $\mathbb Z/n[G]$-modules (universe $1$) and $q\in\mathbb Z$ with finite $q$-cycles. There is a complex $L$ of injective modules with a split homotopy equivalence to $K$, $L^q$ finite and $L^i\cong K^i$ for $i\ne q,q+1$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (K : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ) (q : ℤ)

theorem WeilConjectures.CurveTrace.exists_finite_term_replacement
    (hinj : ∀ i, Injective (K.X i))
    (hcycles : Finite (LinearMap.ker (K.d q (q + 1)).hom)) :
    ∃ (L : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
      (e : HomotopyEquiv L K), e.hom ≫ e.inv = 𝟙 L ∧
        Finite (L.X q) ∧ (∀ i, Injective (L.X i)) ∧
          (∀ i, i ≠ q → i ≠ q + 1 → Nonempty (L.X i ≅ K.X i)) := by sorry
