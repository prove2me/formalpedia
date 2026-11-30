-- Prove2me | Theorems.hex_b0.hex_07.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_g__eq_080adb81d023
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_g__eq_080adb81d023
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:22.432724+00:00
-- url     : https://prove2.me/theorems/b007e2d6-64dd-41a8-9a2d-75f52cbf170c
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods g  eq 080adb81d023: P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods g  eq 080adb81d023
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods g  eq 080adb81d023 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods g  eq 080adb81d023 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L192-L193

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

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_g__eq_080adb81d023 (L : PeriodPair) : g₂ L.lattice.toAddSubgroup = L.g₂ := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«NodalSeriesPeriods».«g₂_eq» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_g__eq_080adb81d023
