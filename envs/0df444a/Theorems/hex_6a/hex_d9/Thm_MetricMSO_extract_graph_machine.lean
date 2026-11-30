-- Prove2me | Theorems.hex_6a.hex_d9.Thm_MetricMSO_extract_graph_machine
-- name    : MetricMSO.extract_graph_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:33:47.018785+00:00
-- url     : https://prove2.me/theorems/6ad9a63a-e02c-45bd-808a-b534a3c99976
-- title:
--   One polynomial-time binary Turing machine extracts the graph from all six CMSO task inputs
-- statement:
--   There is a single binary stack Turing machine and a fixed polynomial $p$ such that on every well-encoded input to any of the six tasks it outputs the graph's self-delimiting vertex count followed by its complete row-major adjacency matrix. It halts within $p(N)+1$ actual machine steps, including on a graph with no vertices.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
open HMBinPacking (OutputsWithin)

namespace MetricMSO

theorem extract_graph_machine :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (task : Task) (I : Instance)
      (φ : Formula) (rV rE : ℕ) (w : Weights I rV rE),
      OutputsWithin M (encodeInput task I φ rV rE w) (encodeGraph I.G)
        (p.eval (encodeInput task I φ rV rE w).length + 1) := by sorry

end MetricMSO
