-- Prove2me | Theorems.hex_97.hex_59.Thm_UnitaryProducts_PaperProof_unified_increment_integral_via_ftc
-- name    : UnitaryProducts.PaperProof.unified_increment_integral_via_ftc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:09:35.264329+00:00
-- url     : https://prove2.me/theorems/975915de-5a0a-5dba-b8e2-fa7299e7b610
-- title:
--   Paper Proof: unified increment integral via ftc
-- statement:
--   Integrate a continuous majorant after the exact increment identity and the
--   norm-integral inequality. This is the route displayed in the affine jump bound in Theorem 4.4.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L123-L142
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L123-L142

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

theorem UnitaryProducts.PaperProof.unified_increment_integral_via_ftc {F : ℝ → E} {g : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F J)
    (hbound : ∀ s ∈ J, ‖derivWithin F J s‖ ≤ g s)
    (hi : IntervalIntegrable g volume 0 1) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    ‖F b - F a‖ ≤ ∫ s in a..b, g s := by sorry
