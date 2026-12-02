-- Prove2me | Theorems.hex_92.hex_cc.Thm_UnitaryProducts_Corrector_frameMult_eq_frameCoeff_series
-- name    : UnitaryProducts.Corrector.frameMult_eq_frameCoeff_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:12.469408+00:00
-- url     : https://prove2.me/theorems/92cc4bb2-aaa5-5b74-afc3-f10bbc56e07c
-- title:
--   Corrector: frame Mult eq frame Coeff series
-- statement:
--   Appendix A: the positive Taylor series and the cotangent formula agree.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractionMultiplier.lean#L16-L22
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractionMultiplier.lean#L16-L22

module
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
set_option autoImplicit true
@[expose] public section
public section
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.frameMult_eq_frameCoeff_series {x : ℝ} (hx : |x| < 2 * π) :
    frameMult x = ∑' n : ℕ, frameCoeff n * x ^ n := by sorry
