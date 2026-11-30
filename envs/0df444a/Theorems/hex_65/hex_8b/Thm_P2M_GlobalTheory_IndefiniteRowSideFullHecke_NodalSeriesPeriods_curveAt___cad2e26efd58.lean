-- Prove2me | Theorems.hex_65.hex_8b.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_curveAt___cad2e26efd58
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_curveAt___cad2e26efd58
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:42.020804+00:00
-- url     : https://prove2.me/theorems/658b9dcf-78f9-51df-9408-19703b21ee70
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods curve At   cad2e26efd58: P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods curve At   cad2e26efd58
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods curve At   cad2e26efd58 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Nodal Series Periods curve At   cad2e26efd58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/NodalSeriesPeriods.lean#L38-L43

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

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_curveAt___cad2e26efd58 {p : ℕ} [Fact p.Prime] (Λ : AddSubgroup ℂ) (h₂ : g₂ Λ ∈ algebraicClosure ℚ ℂ)
    (h₃ : g₃ Λ ∈ algebraicClosure ℚ ℂ) (lam : Place p) (h : disc Λ = 1) :
    (curveAt Λ h₂ h₃ lam).Δ = 1 := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«NodalSeriesPeriods».«curveAt_Δ» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_NodalSeriesPeriods_curveAt___cad2e26efd58
