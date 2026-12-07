-- Prove2me | Theorems.hex_a2.hex_62.Thm_GlobalTheory_PDivLat_isConn_of_retract
-- name    : GlobalTheory.PDivLat.isConn_of_retract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:32:28.871011+00:00
-- url     : https://prove2.me/theorems/a262bf9d-af6a-5fb5-ba87-e087da668318
-- title:
--   PDiv Lat: is Conn of retract
-- statement:
--   The PDiv Lat construction uses the is Conn of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupDatumOfConnectedDualConnected.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupDatumOfConnectedDualConnected.lean#L13-L23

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

theorem GlobalTheory.PDivLat.isConn_of_retract {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [Nontrivial O] {G H : PDivGroup p O}
    (f : H ⟶ G) (r : G ⟶ H) (h : f ≫ r = 𝟙 H) (hG : GlobalTheory.PDivLat.IsConn G) : GlobalTheory.PDivLat.IsConn H := by sorry
