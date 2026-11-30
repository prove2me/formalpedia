-- Prove2me | Theorems.hex_4f.hex_e8.Thm_GlobalTheory_FockPair_fockAct1_eq_kron
-- name    : GlobalTheory.FockPair.fockAct1_eq_kron
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:29:03.639131+00:00
-- url     : https://prove2.me/theorems/4fe822e5-19b5-52d3-9d59-d8705d0e4ed1
-- title:
--   Fock Pair: fock Act1 eq kron
-- statement:
--   The Fock Pair construction uses the fock Act1 eq kron property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActDualPairCommutingLieActions.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActDualPairCommutingLieActions.lean#L9-L10

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_e3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockQuadraticActionMapLieBracketStatement
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
open scoped Kronecker
open GlobalTheory GlobalTheory.FockPair

theorem GlobalTheory.FockPair.fockAct1_eq_kron (p q r s : ℕ) (Y : Mat p q) :
    fockAct1 p q r s Y = omAct p q r s (Y ⊗ₖ (1 : Mat r s)) := by sorry
