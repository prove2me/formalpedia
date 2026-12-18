-- Prove2me | Theorems.hex_78.hex_c7.Thm_BudgetWelfare_proposition_15_ladder_bound
-- name    : BudgetWelfare.proposition_15_ladder_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:44.356515+00:00
-- url     : https://prove2.me/theorems/78c76bcc-bbd3-5c33-a55d-876438e5a113
-- title:
--   Proposition 15 — Ladder's welfare ratio is at most $\max_\ell n\ell/(n+(\ell-1)^2)$
-- statement:
--   **Proposition 15.** For every profile $P \in \mathcal P_{n,m}$, if $a$ is the outcome of Ladder then $\frac{w(a^{Opt})}{w(a)} \le \max_{\ell \in [n]} \frac{n\ell}{n + (\ell-1)^2}$, i.e. every $b \in \Delta(m-1)$ has $w(b) \le \max_{\ell} \frac{n\ell}{n+(\ell-1)^2}\, w(a)$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 15, p. 45 (PDF p. 46)

import Mathlib
import Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Proposition 15** (arXiv:2602.23027v2, p. 45, PDF p. 46): for every profile `P ∈ 𝒫_{n,m}`, if
`a` is the outcome of Ladder then `w(a^Opt)/w(a) ≤ max_{ℓ ∈ [n]} nℓ/(n + (ℓ − 1)²)`, written
cross-multiplied: `w(b) ≤ max_ℓ nℓ/(n + (ℓ−1)²) · w(a)` for every `b ∈ Δ(m−1)`. -/
theorem proposition_15_ladder_bound (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m) :
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ ladderBound n * welfare P (ladder P) := by sorry

end BudgetWelfare
