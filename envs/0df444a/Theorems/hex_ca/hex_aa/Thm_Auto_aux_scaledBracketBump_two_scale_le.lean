-- Prove2me | Theorems.hex_ca.hex_aa.Thm_Auto_aux_scaledBracketBump_two_scale_le
-- name    : Auto.aux_scaledBracketBump_two_scale_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:42:05.869393+00:00
-- url     : https://prove2.me/theorems/caaadf19-6533-596f-8b8c-027aaed97c36
-- title:
--   Auto: aux scaled Bracket Bump two scale le
-- statement:
--   This auxiliary comparison replaces a scale lying between `t` and `2t` by `t` in the
--   second-order bracket bump.  It is the elementary scale comparison used in both orientation
--   cases of the kernel estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L777-L800
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L777-L800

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

theorem Auto.aux_scaledBracketBump_two_scale_le {t s x : ℝ}
    (ht : 0 < t) (hts : t ≤ s) (hst : s ≤ 2 * t) :
    scaledBracketBump 2 s x ≤ 2 * scaledBracketBump 2 t x := by sorry
