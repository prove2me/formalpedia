-- Prove2me | Theorems.hex_6f.hex_5b.Thm_Auto_aux_reduction_orientation_one_total_integrable
-- name    : Auto.aux_reduction_orientation_one_total_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:21:45.110326+00:00
-- url     : https://prove2.me/theorems/6f5b9100-4be1-5ff4-b2e5-f7fedec34fc1
-- title:
--   Auto: aux reduction orientation one total integrable
-- statement:
--   Integrability of the two combined post-loss occurrences in the
--   positive-height orientation-one case.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2249-L2319
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2249-L2319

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

theorem Auto.aux_reduction_orientation_one_total_integrable (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Integrable (fun p : ℝ =>
      (scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ +
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p)) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) := by sorry
