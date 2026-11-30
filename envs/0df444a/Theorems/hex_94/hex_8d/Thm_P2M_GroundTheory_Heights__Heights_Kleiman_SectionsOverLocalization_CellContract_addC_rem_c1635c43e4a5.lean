-- Prove2me | Theorems.hex_94.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_rem_c1635c43e4a5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_rem_c1635c43e4a5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:31:21.596244+00:00
-- url     : https://prove2.me/theorems/948db70a-495a-5dbb-be53-36e857cece88
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract add C rem c1635c43e4a5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract add C
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract add C rem c1635c43e4a5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract add C rem c1635c43e4a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L157-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L157-L160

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_rem_c1635c43e4a5 {c : ∀ k, ι k} {I : ∀ k, Finset (ι k)} {k : K} (h : c k ∈ I k) :
    addC c (rem I ⟨k, c k⟩) k = I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«addC_rem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_rem_c1635c43e4a5
