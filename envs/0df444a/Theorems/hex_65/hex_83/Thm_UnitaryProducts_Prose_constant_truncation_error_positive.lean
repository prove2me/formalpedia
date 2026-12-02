-- Prove2me | Theorems.hex_65.hex_83.Thm_UnitaryProducts_Prose_constant_truncation_error_positive
-- name    : UnitaryProducts.Prose.constant_truncation_error_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:17.284626+00:00
-- url     : https://prove2.me/theorems/6583dd35-44da-51cd-b42f-00e3b58116bf
-- title:
--   Prose: constant truncation error positive
-- statement:
--   Section 5: a constant positive input can have strictly positive truncation error
--   at every time. At zero binary places, the constant input `1/2` truncates to zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L104-L110
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L104-L110

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.constant_truncation_error_positive :
    ∃ x : ℝ, ∀ _t : ℝ, 0 < x - truncBits 0 x := by sorry
