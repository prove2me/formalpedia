-- Prove2me | Theorems.hex_a1.hex_f7.Thm_GlobalTheory_FockPair_pair_lie_commute
-- name    : GlobalTheory.FockPair.pair_lie_commute
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:20:54.415851+00:00
-- url     : https://prove2.me/theorems/a1f7809e-2c13-49ee-b781-198af683caba
-- title:
--   Fock Pair: pair lie commute
-- statement:
--   The Fock Pair construction uses the pair lie commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActDualPairCommutingLieActions.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActDualPairCommutingLieActions.lean#L15-L30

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

theorem GlobalTheory.FockPair.pair_lie_commute : ∀ (p q r s : ℕ), IsLieAct (fockAct1 p q r s) ∧
    IsLieAct (fockAct2 p q r s) ∧ ∀ (Y : Mat p q) (Z : Mat r s),
      fockAct1 p q r s Y * fockAct2 p q r s Z = fockAct2 p q r s Z * fockAct1 p q r s Y := by sorry
