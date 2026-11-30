-- Prove2me | Theorems.hex_4d.hex_6d.Thm_GlobalTheory_WeilOrbit_exists_compact_cover
-- name    : GlobalTheory.WeilOrbit.exists_compact_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:51.318693+00:00
-- url     : https://prove2.me/theorems/4d6db0b7-1375-5174-8261-5b102e61cc6e
-- title:
--   Weil Orbit: exists compact cover
-- statement:
--   The Weil Orbit construction uses the exists compact cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilIntegrationFormulaOrbit.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilIntegrationFormulaOrbit.lean#L31-L45

import Mathlib
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueHaarOfInvariantRadonOnCosets
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.WeilOrbit

theorem GlobalTheory.WeilOrbit.exists_compact_cover {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (H : Subgroup G) {C : Set (G ⧸ H)} (hC : IsCompact C) :
    ∃ K : Set G, IsCompact K ∧ C ⊆ (QuotientGroup.mk : G → G ⧸ H) '' K := by sorry
