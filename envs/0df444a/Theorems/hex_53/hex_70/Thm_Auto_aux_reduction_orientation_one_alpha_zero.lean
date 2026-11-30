-- Prove2me | Theorems.hex_53.hex_70.Thm_Auto_aux_reduction_orientation_one_alpha_zero
-- name    : Auto.aux_reduction_orientation_one_alpha_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:22.303766+00:00
-- url     : https://prove2.me/theorems/5370c33b-fd4b-4806-9f75-c540bcd3ee67
-- title:
--   Auto: aux reduction orientation one alpha zero
-- statement:
--   The stationary (`α = 0`) post-loss occurrence in the positive-height
--   rotated case is controlled in exact `W 1` coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1329-L1392
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1329-L1392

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

theorem Auto.aux_reduction_orientation_one_alpha_zero (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam w₀ *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) ≤
      2 ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁) := by sorry
