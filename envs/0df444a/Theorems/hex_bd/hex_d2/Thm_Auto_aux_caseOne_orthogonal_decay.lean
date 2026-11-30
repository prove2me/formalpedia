-- Prove2me | Theorems.hex_bd.hex_d2.Thm_Auto_aux_caseOne_orthogonal_decay
-- name    : Auto.aux_caseOne_orthogonal_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:53:16.992134+00:00
-- url     : https://prove2.me/theorems/bdd2903d-b415-540c-b587-0c57ae473b59
-- title:
--   Auto: aux case One orthogonal decay
-- statement:
--   The two-term real-exponent orthogonal decay used to turn the remaining case-one
--   three-bump integral into its two `M₂` products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3189-L3227
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3189-L3227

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

theorem Auto.aux_caseOne_orthogonal_decay (x y lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBumpReal (3 / 2 : ℝ) lam y *
      scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2) ≤
      8 *
        (scaledBracketBumpReal (3 / 2 : ℝ) lam y *
            scaledBracketBumpReal (3 / 2 : ℝ) t x +
          scaledBracketBumpReal (3 / 2 : ℝ) lam ((x + y) / Real.sqrt 2) *
            scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2)) := by sorry
