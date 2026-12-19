-- Prove2me | Theorems.hex_77.hex_ab.Thm_AIWorkflow_proposition_3
-- name    : AIWorkflow.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:52:46.174454+00:00
-- url     : https://prove2.me/theorems/77ab8f5e-a038-5460-8bb6-73cb2a361e82
-- title:
--   Proposition 3 — exact short-run deployment by dynamic programming
-- statement:
--   There is one real-RAM program and a constant $C>0$ such that, for every $m$-step workflow written in the input cells, the program halts within $Cm^2$ machine steps and its output cells encode a feasible AI strategy attaining the minimum in Problem (1).
--
--   Differences from the source:
--   - reading: the AI strategy solving Problem (1) can be calculated in time $O(m^2)$, with no machine model named → one uniform real-RAM program (unit-cost rational constants, $+,-,\times,/$, log, floor, indirect addressing, comparisons) halts within $Cm^2$ steps on every workflow with output cells encoding an optimal strategy; reason: Appendix B.4 counts unit-cost arithmetic and table operations on real inputs; the real RAM is the standard model for that count, and the step count cannot be self-reported
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Proposition 3, p. 31 (PDF 31), proof OA-17-OA-18 (PDF 62-63)

import Mathlib
import Definitions.hex_28.hex_e9.Def_AIWorkflow_LongRunData

namespace AIWorkflow

/-- Demirer et al., arXiv:2606.15960v2, Proposition 3, p. 31 / PDF 31.
One real-RAM program, the same for every number of steps `m`, reads the workflow from its input
cells, halts within `C m²` machine steps, and leaves in its output cells the code of a feasible
AI strategy attaining the minimum of Problem (1). -/
theorem proposition_3 :
    ∃ (P : List RAMInstr) (C : ℝ), 0 < C ∧
      ∀ {m : ℕ} (W : Workflow m),
        RAMHaltsWithin P (shortRunInput W) (C * (m : ℝ) ^ 2) (fun mem =>
          ∃ tasks, IsStrategy W tasks ∧ EncodesStrategy tasks mem ∧
            IsShortRunMinimum W (shortRunCost W tasks)) := by sorry

end AIWorkflow
