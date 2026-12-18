-- Prove2me | Theorems.hex_db.hex_28.Thm_BudgetWelfare_proposition_6_lower_bound_m
-- name    : BudgetWelfare.proposition_6_lower_bound_m
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:14.811572+00:00
-- url     : https://prove2.me/theorems/db2897d6-2a6d-5fae-a5b2-fad1db0eccd1
-- title:
--   Proposition 6 — every single-minded proportional mechanism loses $\beta^\star(m) - \varepsilon$ on some profile
-- statement:
--   **Proposition 6.** For every $m \ge 2$, every single-minded proportional budget aggregation mechanism $A$ and every $\varepsilon > 0$, there exist $n \ge 1$ and a profile $P \in \mathcal P_{n,m}$ with $w_{Opt}/w(A(P)) \ge \beta^\star(m) - \varepsilon$, i.e. some $b \in \Delta(m-1)$ has $w(b) \ge (\beta^\star(m) - \varepsilon)\, w(A(P))$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 6, p. 12 (PDF p. 13); proof Appendix A.2, p. 26 (PDF p. 27)

import Mathlib
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional

namespace BudgetWelfare

/-- **Proposition 6** (arXiv:2602.23027v2, p. 12, PDF p. 13; proof Appendix A.2, PDF p. 27): for
every `m ≥ 2`, every single-minded proportional budget aggregation mechanism `A` and every
`ε > 0`, there exist `n ∈ ℕ` and `P ∈ 𝒫_{n,m}` with `w_Opt / w(A(P)) ≥ β⋆(m) − ε`, written
cross-multiplied: some `b ∈ Δ(m−1)` has `w(b) ≥ (β⋆(m) − ε) · w(A(P))`. -/
theorem proposition_6_lower_bound_m (m : ℕ) (hm : 2 ≤ m) (A : Mechanism) (hA : IsMechanism A)
    (hsm : SMProportional A) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ P : Profile n m, ∃ b ∈ stdSimplex ℝ (Fin m),
      (betaStar m - ε) * welfare P (A P) ≤ welfare P b := by sorry

end BudgetWelfare
