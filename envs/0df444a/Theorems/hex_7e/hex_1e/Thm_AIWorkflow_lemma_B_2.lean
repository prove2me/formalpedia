-- Prove2me | Theorems.hex_7e.hex_1e.Thm_AIWorkflow_lemma_B_2
-- name    : AIWorkflow.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:34.739501+00:00
-- url     : https://prove2.me/theorems/7e1e4a4f-18f3-5555-816c-55093129149d
-- title:
--   Lemma B.2 — fragmentation lower bound when manual costs are at least one
-- statement:
--   For every nonempty finite workflow with $t_i^A=1$ and $t_i^M\ge1$ for every step, $FI\ge(1/4)OPT$.
--
--   Differences from the source:
--   - encoding: a finite sequence and its independent Bernoulli failures → a positive-length `Fin m` workflow and an exact finite sum over Boolean outcomes; reason: finite reindexing and product weights give the same expectation
--   - encoding: OPT is the minimum over all AI strategies → `IsShortRunMinimum W OPT` is a witnessed attained minimum; reason: avoids default-value infima and is equivalent for the finite nonempty feasible set
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Lemma B.2, OA-11 (PDF 56)

import Mathlib
import Definitions.hex_9f.hex_bf.Def_AIWorkflow_fragmentationIndex

namespace AIWorkflow

/-- Demirer et al., arXiv:2606.15960v2, Lemma B.2, OA-11 / PDF 56. -/
theorem lemma_B_2 {m : ℕ} (W : Workflow m)
    (hnorm : ∀ i, W.verifyTime i = 1) (hmanual : ∀ i, 1 ≤ W.manualTime i)
    (OPT : ℝ) (hOPT : IsShortRunMinimum W OPT) :
    (1 / 4 : ℝ) * OPT ≤ fragmentationIndex W := by sorry

end AIWorkflow
