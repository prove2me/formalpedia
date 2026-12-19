-- Prove2me | Theorems.hex_c7.hex_b2.Thm_AIWorkflow_proposition_1
-- name    : AIWorkflow.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:46.60086+00:00
-- url     : https://prove2.me/theorems/c7b204b2-763f-5864-9156-199718ad202f
-- title:
--   Proposition 1 — overturning comparative advantage
-- statement:
--   For every middle-step parameter triple in the model's domain (nonnegative manual time, positive verification time, success probability in $(0,1]$) with a strict human comparative advantage $t_k^M<t_k^A/q_k$, there is a nonempty open set of neighbor parameters (positive costs, success probabilities in $(0,1)$) on which the cost-minimizing local arrangement executes the middle step by AI. With the three cost pairs fixed, if AI executes the middle step at success probabilities $(q_{k-1},q_k,q_{k+1})$ (with the advantage holding there), it does so at every coordinatewise larger triple in $(0,1]^3$. AI execution includes automation in a longer chain and augmentation, including standalone augmentation after an improvement overturns the original advantage; ties are assigned manually.
--
--   Differences from the source:
--   - encoding: outside execution is fixed and no chain crosses the three-step block → the theorem is stated directly on the isolated three-step cost problem with its four chain arrangements and standalone augmentation; reason: outside costs cancel and the no-crossing condition makes this exactly the source's local feasible set
--   - reading: the proposition does not state how a cost tie is assigned → AI execution is a strict improvement over leaving the middle step manual; reason: Appendix B.1, OA-4 / PDF 49 explicitly says ties go to manual execution
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Proposition 1, p. 14 (PDF 14), proof OA-4-OA-10 (PDF 49-55)

import Mathlib
import Definitions.hex_a2.hex_8f.Def_AIWorkflow_Workflow

namespace AIWorkflow

/-- Demirer et al., arXiv:2606.15960v2, Proposition 1, p. 14 / PDF 14.
The first conjunct is the nonempty-open-set claim, uniformly over every size of the middle
step's strict human advantage.  The second is coordinatewise monotonicity at fixed costs. -/
theorem proposition_1 :
    (∀ middle : StepParameters,
      ValidStepParameters middle →
      stepManual middle < stepVerify middle / stepSuccess middle →
      ∃ U : Set NeighborParameters,
        U.Nonempty ∧ IsOpen U ∧
        ∀ n ∈ U, InteriorNeighborParameters n ∧
          LocalAIExecutesMiddle (localParameters n middle)) ∧
    (∀ p p' : Fin 3 → StepParameters,
      (∀ i, ValidStepParameters (p i) ∧ ValidStepParameters (p' i)) →
      (∀ i, stepManual (p' i) = stepManual (p i) ∧
        stepVerify (p' i) = stepVerify (p i) ∧
        stepSuccess (p i) ≤ stepSuccess (p' i)) →
      stepManual (p 1) < stepVerify (p 1) / stepSuccess (p 1) →
      LocalAIExecutesMiddle p → LocalAIExecutesMiddle p') := by sorry

end AIWorkflow
