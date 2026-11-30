-- Prove2me | Theorems.hex_cb.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_telescope_f73b804d731a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_telescope_f73b804d731a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:47.144954+00:00
-- url     : https://prove2.me/theorems/cb65609a-dee6-501d-b99f-e8ce4a3776f8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract telescope f73b804d731a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract telesc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract telescope f73b804d731a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract telescope f73b804d731a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L220-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L220-L246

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_telescope_f73b804d731a {M : Type} [AddCommGroup M] (g : Finset K → M) (s : Finset K) :
    ∑ k ∈ s, (g (s.filter (· < k)) - g (s.filter (· ≤ k))) = g ∅ - g s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«telescope» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_telescope_f73b804d731a
