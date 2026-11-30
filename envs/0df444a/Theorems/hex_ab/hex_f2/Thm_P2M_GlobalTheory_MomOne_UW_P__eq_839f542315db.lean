-- Prove2me | Theorems.hex_ab.hex_f2.Thm_P2M_GlobalTheory_MomOne_UW_P__eq_839f542315db
-- name    : P2M_GlobalTheory_MomOne_UW_P__eq_839f542315db
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:50:47.853149+00:00
-- url     : https://prove2.me/theorems/abf2977a-9c78-4d6d-9fdc-bdd69b47d668
-- title:
--   P2 M Global Theory Mom One UW P  eq 839f542315db: P2 M Global Theory Mom One UW P  eq 839f542315db
-- statement:
--   The P2 M Global Theory Mom One UW P  eq 839f542315db construction uses the P2 M Global Theory Mom One UW P  eq 839f542315db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean#L45-L50

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)

theorem P2M_GlobalTheory_MomOne_UW_P__eq_839f542315db (h : M.Ok) (z : ℂ) : ℘'[M.L] z =
    M.c ^ 3 * (2 * M.y z + M.ι.symm M.W.a₁ * M.x z + M.ι.symm M.W.a₃) := by sorry

alias «GlobalTheory».«MomOne».«UW».«P'_eq» := P2M_GlobalTheory_MomOne_UW_P__eq_839f542315db
