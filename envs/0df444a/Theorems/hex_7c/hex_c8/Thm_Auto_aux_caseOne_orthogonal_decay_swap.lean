-- Prove2me | Theorems.hex_7c.hex_c8.Thm_Auto_aux_caseOne_orthogonal_decay_swap
-- name    : Auto.aux_caseOne_orthogonal_decay_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:37:43.99783+00:00
-- url     : https://prove2.me/theorems/7cc8225c-80ab-54ba-85c9-8f9e087ee40c
-- title:
--   Auto: aux case One orthogonal decay swap
-- statement:
--   The Auto construction uses the aux case One orthogonal decay swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3229-L3244
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3229-L3244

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

theorem Auto.aux_caseOne_orthogonal_decay_swap (x y lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBumpReal (3 / 2 : ℝ) lam x *
      scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2) ≤
      8 *
        (scaledBracketBumpReal (3 / 2 : ℝ) lam x *
            scaledBracketBumpReal (3 / 2 : ℝ) t y +
          scaledBracketBumpReal (3 / 2 : ℝ) lam ((x + y) / Real.sqrt 2) *
            scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2)) := by sorry
