-- Prove2me | Theorems.hex_6f.hex_9d.Thm_GlobalTheory_T_pDivisibleGroup_datum_of_connected_dual_connected
-- name    : GlobalTheory.T.pDivisibleGroup_datum_of_connected_dual_connected
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:29:48.992641+00:00
-- url     : https://prove2.me/theorems/6f9de513-260e-528a-b0c2-a5fbe9d69de2
-- title:
--   T: p Divisible Group datum of connected dual connected
-- statement:
--   The T construction uses the p Divisible Group datum of connected dual connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupDatumOfConnectedDualConnectedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupDatumOfConnectedDualConnectedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupDatumOfConnectedDualConnected
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_76.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupDatumOfConnectedDualConnectedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pDivisibleGroup_datum_of_connected_dual_connected : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), (∀ G : PDivGroup p O, GlobalTheory.PDivLat.IsConn G → GlobalTheory.PDivLat.IsConn G.dual → HasDatum hε G) → ∀ G : PDivGroup p O, HasDatum hε G := by sorry
