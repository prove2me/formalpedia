-- Prove2me | Theorems.hex_8f.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_good_6f998ec89b55
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_good_6f998ec89b55
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:04:16.288147+00:00
-- url     : https://prove2.me/theorems/8f787299-929c-555f-8b49-202ae6e655b4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract cone Op of good 6f998ec89b55: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract cone Op of good 6f998ec89b55 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract cone Op of good 6f998ec89b55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L283-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L283-L285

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
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_good_6f998ec89b55 {k : K} {f : (∀ k, Finset (ι k)) → Ω} {I : ∀ k, Finset (ι k)} (h : Good y I)
    (hk : c k ∉ I k) : coneOp y c k f I = faceSign (addC c I k) k (c k) • f (addC c I k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«coneOp_of_good» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_good_6f998ec89b55
