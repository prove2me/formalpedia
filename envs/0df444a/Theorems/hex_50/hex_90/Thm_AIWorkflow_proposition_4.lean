-- Prove2me | Theorems.hex_50.hex_90.Thm_AIWorkflow_proposition_4
-- name    : AIWorkflow.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:52:46.294031+00:00
-- url     : https://prove2.me/theorems/50904b98-9be7-5150-9b8f-cbb918b28b22
-- title:
--   Proposition 4 — long-run AI deployment and job-design approximation scheme
-- statement:
--   There is one real-RAM program and a constant $C>0$ such that, for every workflow whose skill and time costs and nonzero hand-off costs lie in $[1/B,B]$ with $B>0$, and every $\varepsilon>0$, the program run on $m,B,\varepsilon$ and the data halts within $C\,m^4\max\{1,\varepsilon^{-1}\}^2\max\{1,\log(mB)\}^2$ machine steps and its output cells encode a feasible AI strategy and job design whose Equation-(8) cost is at most $(1+\varepsilon)$ times the minimum. Zero hand-offs remain allowed and the final hand-off is zero.
--
--   Differences from the source:
--   - reading: the pair can be computed in time $O(m^4\varepsilon^{-2}\log^2(mB))$ via dynamic programming, with no machine model named → one uniform real-RAM program (unit-cost rational constants, $+,-,\times,/$, log, floor, indirect addressing, comparisons) halts within the bound on every admissible input with output cells encoding the pair; reason: Appendix B.5 counts unit-cost arithmetic, rounding to powers of $1+\varepsilon'$ and table look-ups; the real RAM with floor and indirect addressing is the model that count assumes, and the step count cannot be self-reported
--   - reading: the factors $\varepsilon^{-2}$ and $\log^2(mB)$ → $\max\{1,\varepsilon^{-1}\}^2$ and $\max\{1,\log(mB)\}^2$; reason: the usual floor of asymptotic factors (Appendix B.5, OA-21 / PDF 66: rounding changes the level counts by an additive constant); read literally for all $\varepsilon>0$ and $mB\ge1$ the bound tends to $0$ as $\varepsilon\to\infty$ or $mB\to1$, while any program must spend at least one step (e.g. $m=1$, $\varepsilon=B^4/2$, large $B$, where neither fixed output is within $1+\varepsilon$ of the optimum); for $\varepsilon\le1$ and $mB\ge e$ the bound is the printed one
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Proposition 4, p. 32 (PDF 32), proof OA-18-OA-21 (PDF 63-66)

import Mathlib
import Definitions.hex_28.hex_e9.Def_AIWorkflow_LongRunData

namespace AIWorkflow

/-- Demirer et al., arXiv:2606.15960v2, Proposition 4, p. 32 / PDF 32.
One real-RAM program, the same for every input, reads `m`, `B`, `ε` and the workflow data, halts
within `C m⁴ max(1, ε⁻¹)² max(1, log(mB))²` machine steps, and leaves in its output cells the code
of a feasible AI strategy and job design whose long-run cost (8) is at most `(1 + ε)` times the
minimum. -/
theorem proposition_4 :
    ∃ (P : List RAMInstr) (C : ℝ), 0 < C ∧
      ∀ {m : ℕ} (W : Workflow m) (L : LongRunData W) (B ε OPT : ℝ),
        0 < B → 0 < ε → CostsBounded W L B → IsLongRunMinimum W L OPT →
        RAMHaltsWithin P (longRunInput W L B ε)
          (C * (m : ℝ) ^ 4 * accuracyFactor ε ^ 2 * complexityLog ((m : ℝ) * B) ^ 2)
          (fun mem => ∃ tasks jobs, IsStrategy W tasks ∧ IsJobDesign tasks jobs ∧
            EncodesStrategy tasks mem ∧ EncodesJobs jobs mem ∧
            longRunCost W L jobs ≤ (1 + ε) * OPT) := by sorry

end AIWorkflow
