-- Prove2me | Theorems.hex_67.hex_a7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_eisSum_eq_G
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.eisSum_eq_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:40.746636+00:00
-- url     : https://prove2.me/theorems/67a7ff54-09d6-44c2-b63b-92364fd6c21b
-- title:
--   Nodal Series Periods: eis Sum eq G
-- statement:
--   The Nodal Series Periods construction uses the eis Sum eq G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L183-L190

import Mathlib
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods

theorem GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.eisSum_eq_G (L : PeriodPair) {k : ℕ} (hk : k ≠ 0) :
    eisSum L.lattice.toAddSubgroup k = L.G k := by sorry
