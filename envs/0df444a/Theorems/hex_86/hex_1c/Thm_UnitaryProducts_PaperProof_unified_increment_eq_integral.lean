-- Prove2me | Theorems.hex_86.hex_1c.Thm_UnitaryProducts_PaperProof_unified_increment_eq_integral
-- name    : UnitaryProducts.PaperProof.unified_increment_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:39.481184+00:00
-- url     : https://prove2.me/theorems/861c9ebe-1779-5e0f-b13f-33d041014c18
-- title:
--   Paper Proof: unified increment eq integral
-- statement:
--   the affine jump bound in Theorem 4.4: an increment of a C1 curve is exactly the integral of its
--   within derivative, including subintervals meeting the endpoints of `[0,1]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L24-L42
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L24-L42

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

theorem UnitaryProducts.PaperProof.unified_increment_eq_integral {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    F b - F a = ∫ s in a..b, derivWithin F J s := by sorry
