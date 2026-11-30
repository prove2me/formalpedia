-- Prove2me | Theorems.hex_8c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_setC_ab4d59ea9e56
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_setC_ab4d59ea9e56
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:33:11.534216+00:00
-- url     : https://prove2.me/theorems/8cd44f5e-b824-58dc-a6e4-1a8515eb5107
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract set C set C ab4d59ea9e56: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract set
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract set C set C ab4d59ea9e56 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract set C set C ab4d59ea9e56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L199-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L199-L208

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
omit [Fintype K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_setC_ab4d59ea9e56 {c : ∀ k, ι k} {T : Finset K} {I : ∀ k, Finset (ι k)} {k : K} (hk : k ∉ T) :
    setC c {k} (setC c T I) = setC c (insert k T) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«setC_setC» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_setC_ab4d59ea9e56
