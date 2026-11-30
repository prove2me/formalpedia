-- Prove2me | Theorems.hex_d4.hex_9e.Thm_Auto_aux_caseOne_threeBump_to_fourM2
-- name    : Auto.aux_caseOne_threeBump_to_fourM2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:14.732434+00:00
-- url     : https://prove2.me/theorems/d49e0ab8-3e55-56b2-83e2-a7d763b7541a
-- title:
--   Auto: aux case One three Bump to four M2
-- statement:
--   The orientation-zero three-bump contribution is controlled by the four `M₂` terms
--   arising from the orthogonal-coordinate split.  The harmless `√2` rescalings make the
--   coordinate identities exact in the formal `W 1` convention.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3505-L3701
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3505-L3701

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_caseOne_threeBump_to_fourM2 (w0 w1 lam t0 t1 : ℝ)
    (hlam : 0 < lam) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (ht0lam : t0 ≤ lam) (ht1lam : t1 ≤ lam) :
    (∫ p : ℝ, scaledBracketBumpReal 2 lam (w0 + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t0 (-w1 - p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t1 (w1 - p)) ≤
      16 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
        C_twoBumpEstimate (3 / 2) (3 / 2) *
          (scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0) (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (w0 - w1) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1) (w0 + w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t0)
                (Real.sqrt 2 * w1) +
            scaledBracketBumpReal (3 / 2 : ℝ) lam (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * t1)
                (Real.sqrt 2 * w1)) := by sorry
