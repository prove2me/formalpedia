-- Prove2me | Theorems.hex_56.hex_02.Thm_MetricMSO_decide_machine_of_count
-- name    : MetricMSO.decide_machine_of_count
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:06:32.581815+00:00
-- url     : https://prove2.me/theorems/5602f4b3-f8bd-4274-970a-64634bb8213a
-- title:
--   A uniform binary Turing reduction from CMSO decision to exact counting
-- statement:
--   Given any binary multitape stack Turing machine $C$, one can construct a single decision machine $D$. Whenever $C$ produces the correct count on a well-scoped instance in $t$ steps, $D$ produces the correct decision on the same instance within $t+40(N+1)^2$ steps, where $N$ is the length of the decision input. The formula and graph need not be fixed when $D$ is chosen.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_58.hex_2e.Def_MetricMSO_IsFormulaIn
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open HMBinPacking (OutputsWithin)

namespace MetricMSO

theorem decide_machine_of_count (C : Turing.TM2ComputableAux Bool Bool) :
    ∃ D : Turing.TM2ComputableAux Bool Bool, ∀ (I : Instance) (rV rE : ℕ) (φ : Formula) (w : Weights I rV rE),
      IsFormulaIn φ rV rE → ∀ (out : List Bool) (t : ℕ),
      CorrectAnswer .count I φ rV rE w out →
      OutputsWithin C (encodeInput .count I φ rV rE w) out t →
      ∃ ans, CorrectAnswer .decide I φ rV rE w ans ∧
        OutputsWithin D (encodeInput .decide I φ rV rE w) ans
          (t + 40 * ((encodeInput .decide I φ rV rE w).length + 1)^2) := by sorry

end MetricMSO
