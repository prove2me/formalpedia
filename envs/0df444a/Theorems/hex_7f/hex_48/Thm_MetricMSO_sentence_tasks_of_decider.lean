-- Prove2me | Theorems.hex_7f.hex_48.Thm_MetricMSO_sentence_tasks_of_decider
-- name    : MetricMSO.sentence_tasks_of_decider
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:29:33.732486+00:00
-- url     : https://prove2.me/theorems/7f481dfe-6a41-45c8-b4f1-2b6da28218ca
-- title:
--   All six tasks on closed CMSO sentences reduce to one binary decision run
-- statement:
--   Given any decision machine and any of the six graph-logic tasks, there is a single machine for that task on closed sentences. If the decision machine answers correctly in $t$ steps, the new machine answers correctly within $t+2N+32$ steps, where $N$ is the task input length. This includes the minimizing and maximizing assignments with their weights and the two counts of optimal assignments.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open HMBinPacking (OutputsWithin)

namespace MetricMSO

theorem sentence_tasks_of_decider (D : Turing.TM2ComputableAux Bool Bool) (task : Task) :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ (I : Instance) (φ : Formula) (w : Weights I 0 0)
      (out : List Bool) (t : ℕ), CorrectAnswer .decide I φ 0 0 w out →
      OutputsWithin D (encodeInput .decide I φ 0 0 w) out t →
      ∃ ans, CorrectAnswer task I φ 0 0 w ans ∧
        OutputsWithin M (encodeInput task I φ 0 0 w) ans
          (t + 2*(encodeInput task I φ 0 0 w).length + 32) := by sorry

end MetricMSO
