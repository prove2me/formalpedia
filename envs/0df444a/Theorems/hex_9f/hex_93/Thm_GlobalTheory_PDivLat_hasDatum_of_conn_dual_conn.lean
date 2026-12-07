-- Prove2me | Theorems.hex_9f.hex_93.Thm_GlobalTheory_PDivLat_hasDatum_of_conn_dual_conn
-- name    : GlobalTheory.PDivLat.hasDatum_of_conn_dual_conn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:16.961032+00:00
-- url     : https://prove2.me/theorems/9f9308a7-1010-5185-ac52-9d608b1c9abd
-- title:
--   PDiv Lat: has Datum of conn dual conn
-- statement:
--   The PDiv Lat construction uses the has Datum of conn dual conn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupDatumOfConnectedDualConnected.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupDatumOfConnectedDualConnected.lean#L25-L38

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_ca.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingOfIntegers
import Definitions.hex_40.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToLinTransposeDot
import Definitions.hex_f8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTransport
import Definitions.hex_2c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalRingOfSubsingletonPoints
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupDatumOfConnectedDualConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.PDivLat

theorem GlobalTheory.PDivLat.hasDatum_of_conn_dual_conn : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), (∀ G : PDivGroup p O, GlobalTheory.PDivLat.IsConn G → GlobalTheory.PDivLat.IsConn G.dual → HasDatum hε G) → ∀ G : PDivGroup p O, HasDatum hε G := by sorry
