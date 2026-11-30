-- Prove2me | Theorems.hex_c2.hex_3b.Thm_Auto_aux_reduction_orientation_one_alpha_one_integrable
-- name    : Auto.aux_reduction_orientation_one_alpha_one_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:33.416536+00:00
-- url     : https://prove2.me/theorems/c23b9021-984a-42eb-bafb-665d28c035d3
-- title:
--   Auto: aux reduction orientation one alpha one integrable
-- statement:
--   The translated summand of the positive-height `W 1` profile is
--   integrable; it is extracted from the same combined profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2383-L2444
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2383-L2444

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

theorem Auto.aux_reduction_orientation_one_alpha_one_integrable
    (w₀ w₁ lam t₀ t₁ : ℝ) (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) := by sorry
