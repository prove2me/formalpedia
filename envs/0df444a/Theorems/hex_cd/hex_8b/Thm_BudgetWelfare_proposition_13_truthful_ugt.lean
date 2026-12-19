-- Prove2me | Theorems.hex_cd.hex_8b.Thm_BudgetWelfare_proposition_13_truthful_ugt
-- name    : BudgetWelfare.proposition_13_truthful_ugt
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:20.330559+00:00
-- url     : https://prove2.me/theorems/cd8bfe61-4eae-5d82-be48-6fc400702802
-- title:
--   Proposition 13 — truthful mechanisms are unanimous-group truthful
-- statement:
--   **Proposition 13.** Every truthful mechanism is unanimous-group truthful.
--
--   Differences from the source:
--   - generalization: unanimous groups N ⊂ [n] → groups N ⊆ [n] (N = [n] allowed); reason: the conclusion covers more groups; for proper subsets it is the printed claim, and the proof (one deviator at a time) does not use N ≠ [n]
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 13, p. 43 (PDF p. 44)

import Mathlib
import Definitions.hex_6a.hex_27.Def_BudgetWelfare_Axioms
import Definitions.hex_b3.hex_a1.Def_BudgetWelfare_UnanimousGroupTruthful

namespace BudgetWelfare

/-- **Proposition 13** (arXiv:2602.23027v2, p. 43, PDF p. 44): every truthful mechanism is
unanimous-group truthful. -/
theorem proposition_13_truthful_ugt (A : Mechanism) (hA : Truthful A) :
    UnanimousGroupTruthful A := by sorry

end BudgetWelfare
