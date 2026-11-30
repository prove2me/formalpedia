-- Prove2me | Theorems.hex_b7.hex_f1.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PeriodPairingUnitLattice_card_stabilizer_dvd__8c3ff8855458
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_PeriodPairingUnitLattice_card_stabilizer_dvd__8c3ff8855458
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:36.589439+00:00
-- url     : https://prove2.me/theorems/b7f1d876-e2b3-4203-8108-ea64399b0503
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Period Pairing Unit Lattice card stabilizer dvd  8c3ff8855458: P2 M Global Theory Indefinite Row Side Full Hecke Period Pairing Unit Lattice card stab
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Period Pairing Unit Lattice card stabilizer dvd  8c3ff8855458 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Period Pairing Unit Lattice card stabilizer dvd  8c3ff8855458 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodPairingUnitLattice.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodPairingUnitLattice.lean#L82-L85

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodPairingUnitLattice
open Formalism.BasicNotions NumberField
variable (D : D7)

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_PeriodPairingUnitLattice_card_stabilizer_dvd__8c3ff8855458 (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (c : (Tw.fm u μ).clsP) :
    Nat.card ((Tw.fm u μ).stabilizer₂ c) ∣ (D.chTw u μ).DGam := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«PeriodPairingUnitLattice».«card_stabilizer_dvd₂» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_PeriodPairingUnitLattice_card_stabilizer_dvd__8c3ff8855458
