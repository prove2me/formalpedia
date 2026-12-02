-- Prove2me | Theorems.hex_c1.hex_21.Thm_UnitaryProducts_PaperProof_unified_finite_integral_chain
-- name    : UnitaryProducts.PaperProof.unified_finite_integral_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:37.779006+00:00
-- url     : https://prove2.me/theorems/c121cf3c-6f94-5857-84ab-d0810598672c
-- title:
--   Paper Proof: unified finite integral chain
-- statement:
--   Theorem 4.4's common computation: express each increment as its
--   FTC integral and move the norm inside, then sum. Affine pieces use `a=0,b=1`
--   in their normalized coordinate; the smooth curve uses the physical mesh.
--   Both parts of the jump theorem instantiate this one finite calculation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L59-L70
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L59-L70

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.unified_finite_integral_chain (T : ℕ) (F : ℕ → ℝ → E) (a b : ℕ → ℝ)
    (hF : ∀ j < T, ContDiffOn ℝ 1 (F j) J)
    (ha : ∀ j < T, a j ∈ J) (hb : ∀ j < T, b j ∈ J)
    (hab : ∀ j < T, a j ≤ b j) :
    (∑ j ∈ Finset.range T, ‖F j (b j) - F j (a j)‖) =
      (∑ j ∈ Finset.range T, ‖∫ s in a j..b j, derivWithin (F j) J s‖) ∧
    (∑ j ∈ Finset.range T, ‖∫ s in a j..b j, derivWithin (F j) J s‖) ≤
      ∑ j ∈ Finset.range T, ∫ s in a j..b j, ‖derivWithin (F j) J s‖ := by sorry
