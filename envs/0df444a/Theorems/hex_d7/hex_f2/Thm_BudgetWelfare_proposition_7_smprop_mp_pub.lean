-- Prove2me | Theorems.hex_d7.hex_f2.Thm_BudgetWelfare_proposition_7_smprop_mp_pub
-- name    : BudgetWelfare.proposition_7_smprop_mp_pub
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:07.084992+00:00
-- url     : https://prove2.me/theorems/d7f25529-f9ed-5bfe-acfb-51e6085846e3
-- title:
--   Proposition 7 — single-minded proportional moving-phantom mechanisms satisfy proportional upper bounds
-- statement:
--   **Proposition 7.** Every single-minded proportional moving-phantom mechanism satisfies proportional upper bounds.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: "moving-phantom mechanism" (A = A^F for a family of phantom systems F) → IsMovingPhantomMech A: for some phantom family F, A(P) is a normalization-time output of F_n on every profile; reason: same class: A^F's output is the normalization-time output, unique by the cited result of Freeman et al.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 7, p. 29 (PDF p. 30)

import Mathlib
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional
import Definitions.hex_38.hex_cc.Def_BudgetWelfare_PropUpperBounds

namespace BudgetWelfare

/-- **Proposition 7** (arXiv:2602.23027v2, p. 29, PDF p. 30): every single-minded proportional
moving-phantom mechanism satisfies proportional upper bounds. -/
theorem proposition_7_smprop_mp_pub (A : Mechanism) (hmp : IsMovingPhantomMech A)
    (hsm : SMProportional A) : PropUpperBounds A := by sorry

end BudgetWelfare
