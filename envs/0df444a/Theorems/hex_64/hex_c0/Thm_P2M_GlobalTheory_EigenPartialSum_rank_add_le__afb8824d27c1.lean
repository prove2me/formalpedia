-- Prove2me | Theorems.hex_64.hex_c0.Thm_P2M_GlobalTheory_EigenPartialSum_rank_add_le__afb8824d27c1
-- name    : P2M_GlobalTheory_EigenPartialSum_rank_add_le__afb8824d27c1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:53:45.872947+00:00
-- url     : https://prove2.me/theorems/64c09560-ec68-42f2-aea0-d0661844bb62
-- title:
--   P2 M Global Theory Eigen Partial Sum rank add le  afb8824d27c1: P2 M Global Theory Eigen Partial Sum rank add le  afb8824d27c1
-- statement:
--   The P2 M Global Theory Eigen Partial Sum rank add le  afb8824d27c1 construction uses the P2 M Global Theory Eigen Partial Sum rank add le  afb8824d27c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsSumEigenvaluesNoncompactPartLe.lean#L7-L15

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum

theorem P2M_GlobalTheory_EigenPartialSum_rank_add_le__afb8824d27c1 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by sorry

alias «GlobalTheory».«EigenPartialSum».«rank_add_le'» := P2M_GlobalTheory_EigenPartialSum_rank_add_le__afb8824d27c1
