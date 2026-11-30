-- Prove2me | Theorems.hex_74.hex_d9.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_shortCurve___5eef69013126
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_shortCurve___5eef69013126
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:59.854545+00:00
-- url     : https://prove2.me/theorems/74d96e31-f875-414d-97a4-77606e04160e
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods short Curve   5eef69013126: P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods short Curve   5eef69013126
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods short Curve   5eef69013126 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods short Curve   5eef69013126 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L28-L32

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

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_shortCurve___5eef69013126 {K : Type} [Field K] [CharZero K] (a b : K) :
    (shortCurve a b).Δ = a ^ 3 - 27 * b ^ 2 := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«NodalSeriesPeriods».«shortCurve_Δ» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_shortCurve___5eef69013126
