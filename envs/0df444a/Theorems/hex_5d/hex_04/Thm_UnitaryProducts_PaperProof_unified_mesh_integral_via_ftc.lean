-- Prove2me | Theorems.hex_5d.hex_04.Thm_UnitaryProducts_PaperProof_unified_mesh_integral_via_ftc
-- name    : UnitaryProducts.PaperProof.unified_mesh_integral_via_ftc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:09:57.593155+00:00
-- url     : https://prove2.me/theorems/5d04e343-f91b-5cca-8b09-ea6c4fd4224d
-- title:
--   Paper Proof: unified mesh integral via ftc
-- statement:
--   the C² jump bound in Theorem 4.6's full mesh route: replace increments by exact derivative
--   integrals, move norms inside, join cells, and insert the pointwise majorant.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L146-L157
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L146-L157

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

theorem UnitaryProducts.PaperProof.unified_mesh_integral_via_ftc {F : ℝ → E} {g : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F J)
    (hbound : ∀ s ∈ J, ‖derivWithin F J s‖ ≤ g s)
    (hi : IntervalIntegrable g volume 0 1) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.range T, ‖F (((j : ℝ) + 1) / T) - F (j / T)‖) ≤
      ∫ s in (0 : ℝ)..1, g s := by sorry
