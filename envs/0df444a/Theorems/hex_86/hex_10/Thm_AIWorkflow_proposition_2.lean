-- Prove2me | Theorems.hex_86.hex_10.Thm_AIWorkflow_proposition_2
-- name    : AIWorkflow.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:32:11.727715+00:00
-- url     : https://prove2.me/theorems/8610bfcd-2bbe-5bd7-9864-74a163174fbc
-- title:
--   Proposition 2 — the fragmentation index approximates optimal AI deployment cost
-- statement:
--   For every nonempty finite workflow with $t_i^A=1$, $(1/8)OPT\le FI\le(5/4)OPT$. If every manual time is at least one, the stronger lower bound $(1/4)OPT\le FI$ also holds, with the same upper bound.
--
--   Differences from the source:
--   - encoding: a finite sequence and its independent Bernoulli failures → a positive-length `Fin m` workflow and exact enumeration of Boolean outcomes; reason: this is the same finite product distribution and makes every boundary explicit
--   - encoding: OPT is the minimum over every feasible strategy → a witnessed `IsShortRunMinimum` predicate over the source's complete strategy class; reason: prevents an empty/default infimum and does not restrict the optimizer
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Proposition 2, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_9f.hex_bf.Def_AIWorkflow_fragmentationIndex

namespace AIWorkflow

/-- Demirer et al., arXiv:2606.15960v2, Proposition 2, p. 18 / PDF 18. -/
theorem proposition_2 {m : ℕ} (W : Workflow m)
    (hnorm : ∀ i, W.verifyTime i = 1) (OPT : ℝ) (hOPT : IsShortRunMinimum W OPT) :
    ((1 / 8 : ℝ) * OPT ≤ fragmentationIndex W ∧
      fragmentationIndex W ≤ (5 / 4 : ℝ) * OPT) ∧
    ((∀ i, 1 ≤ W.manualTime i) →
      (1 / 4 : ℝ) * OPT ≤ fragmentationIndex W ∧
      fragmentationIndex W ≤ (5 / 4 : ℝ) * OPT) := by sorry

end AIWorkflow
