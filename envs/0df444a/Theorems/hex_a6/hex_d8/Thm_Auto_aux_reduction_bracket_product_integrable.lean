-- Prove2me | Theorems.hex_a6.hex_d8.Thm_Auto_aux_reduction_bracket_product_integrable
-- name    : Auto.aux_reduction_bracket_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:45:13.292958+00:00
-- url     : https://prove2.me/theorems/a6d8cea8-13d6-5c25-a1f9-bf138eb142d7
-- title:
--   Auto: aux reduction bracket product integrable
-- statement:
--   A product of two post-loss bracket bumps is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1280-L1323
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1280-L1323

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_bracket_product_integrable
    (a s₀ s₁ : ℝ) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) s₀ (a + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) s₁ p) := by sorry
