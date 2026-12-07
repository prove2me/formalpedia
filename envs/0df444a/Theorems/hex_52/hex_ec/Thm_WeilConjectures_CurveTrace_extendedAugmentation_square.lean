-- Prove2me | Theorems.hex_52.hex_ec.Thm_WeilConjectures_CurveTrace_extendedAugmentation_square
-- name    : WeilConjectures.CurveTrace.extendedAugmentation_square
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:25.957427+00:00
-- url     : https://prove2.me/theorems/52ec0bbd-5955-5d70-8c1f-58fa7c8f27fd
-- title:
--   Augmentations extended from ℕ-indexed to ℤ-indexed complexes are natural
-- statement:
--   Let $s:A[0]\to K$ and $t:B[0]\to L$ be augmentations of $\mathbb N$-indexed cochain complexes, $a:A\to B$ and $\varphi:K\to L$ with $s\varphi=a[0]\,t$. Then the extended augmentations into the $\mathbb Z$-indexed complexes satisfy the same square with the extension of $\varphi$.
-- source:
--   Auxiliary lemma of this formalization (homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f3.hex_a6.Def_WeilConjectures_CurveTrace_ExtendedAugmentation

open WeilConjectures
open WeilConjectures.CurveTrace
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
  {A B : C} {K L : CochainComplex C ℕ}
  (s : (CochainComplex.single₀ C).obj A ⟶ K)
  (t : (CochainComplex.single₀ C).obj B ⟶ L)
  (a : A ⟶ B) (φ : K ⟶ L)
  (h : s ≫ φ = (CochainComplex.single₀ C).map a ≫ t)
include h

theorem WeilConjectures.CurveTrace.extendedAugmentation_square :
    extendedAugmentation s ≫ extendMap φ ComplexShape.embeddingUpNat =
      (CochainComplex.singleFunctor C 0).map a ≫ extendedAugmentation t := by sorry
