-- Prove2me | Theorems.hex_63.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_wSer_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:56:06.361803+00:00
-- url     : https://prove2.me/theorems/63ebabb0-c954-4acb-8420-cf32367fa4ba
-- title:
--   Nodal Series Periods: w Ser eq
-- statement:
--   The Nodal Series Periods construction uses the w Ser eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L134-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L134-L143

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
variable {A : Type} [CommRing A] (W : WeierstrassCurve A)
open PowerSeries
variable {A : Type} [CommRing A] (W : WeierstrassCurve A)

theorem GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer_eq :
    _root_.GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W = X ^ 3 + C W.a₁ * X * _root_.GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W
      + C W.a₂ * X ^ 2 * _root_.GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W
      + C W.a₃ * _root_.GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W ^ 2
      + C W.a₄ * X * _root_.GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W ^ 2
      + C W.a₆ * _root_.GlobalTheory.IndefiniteRowSideFullHecke.NodalSeriesPeriods.wSer W ^ 3 := by sorry
