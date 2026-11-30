-- Prove2me | Theorems.hex_bc.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_not_0c83cc6a2c70
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_not_0c83cc6a2c70
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:02:47.410456+00:00
-- url     : https://prove2.me/theorems/bc87fcb1-91b7-5066-afe6-4ee3e86d4f3c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif of not 0c83cc6a2c70: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif o
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif of not 0c83cc6a2c70 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif of not 0c83cc6a2c70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L279-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L279-L281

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_not_0c83cc6a2c70 {f : (∀ k, Finset (ι k)) → Ω} {I : ∀ k, Finset (ι k)} (h : ¬ Good y I) :
    dif y f I = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«dif_of_not» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_not_0c83cc6a2c70
