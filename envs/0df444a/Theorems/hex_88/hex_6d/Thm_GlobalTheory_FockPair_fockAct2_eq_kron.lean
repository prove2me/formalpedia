-- Prove2me | Theorems.hex_88.hex_6d.Thm_GlobalTheory_FockPair_fockAct2_eq_kron
-- name    : GlobalTheory.FockPair.fockAct2_eq_kron
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:37:11.986719+00:00
-- url     : https://prove2.me/theorems/886d53a0-fe24-56d3-948b-090ef5f9b638
-- title:
--   Fock Pair: fock Act2 eq kron
-- statement:
--   The Fock Pair construction uses the fock Act2 eq kron property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActDualPairCommutingLieActions.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActDualPairCommutingLieActions.lean#L12-L13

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

theorem GlobalTheory.FockPair.fockAct2_eq_kron (p q r s : ℕ) (Z : Mat r s) :
    fockAct2 p q r s Z = omAct p q r s ((1 : Mat p q) ⊗ₖ Z) := by sorry
