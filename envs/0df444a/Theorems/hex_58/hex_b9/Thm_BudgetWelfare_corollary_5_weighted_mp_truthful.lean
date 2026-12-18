-- Prove2me | Theorems.hex_58.hex_b9.Thm_BudgetWelfare_corollary_5_weighted_mp_truthful
-- name    : BudgetWelfare.corollary_5_weighted_mp_truthful
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:24.115757+00:00
-- url     : https://prove2.me/theorems/58b931f6-3e82-5605-8e71-fdfb50867a0e
-- title:
--   Corollary 5 — weighted moving-phantom mechanisms are strategy-proof
-- statement:
--   **Corollary 5.** Weighted moving-phantom mechanisms are strategy-proof: for every family of phantom systems $F$, every weighted profile $(P,\omega)$ with positive integer weights, voter $i$ and misreport $p'_i \in \Delta(m-1)$, $u_i(B^F(P,\omega)) \ge u_i(B^F((p'_i, P_{-i}),\omega))$, utilities with the true vote $p_i$, for every tie-breaking of the $\Omega_{i,j}$ on either profile.
--
--   Differences from the source:
--   - reading: "strategy-proof" → truthfulness in the weighted setting: no voter gains by a misreport, outputs taken at times of normalization, every tie-breaking; reason: the paper uses strategy-proof and truthful interchangeably (Appendix B.5, "whether truthfulness still holds in the weighted setting")
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: weights ω_i ∈ ℕ → `ω : Fin n → ℕ` with `1 ≤ ω i`; reason: the paper's ℕ is {1, 2, …} (α⋆(n) and phantom systems with f_k(1) ≥ 1 − k/n are stated for every n ∈ ℕ, and [n]_0 = {0} ∪ [n] is introduced separately), so every printed weight is positive
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Corollary 5, p. 44 (PDF p. 45)

import Mathlib
import Definitions.hex_2a.hex_7a.Def_BudgetWelfare_Weighted
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Corollary 5** (arXiv:2602.23027v2, p. 44, PDF p. 45): weighted moving-phantom mechanisms are
strategy-proof: for every family of phantom systems `F`, weighted profile `(P, ω)` (positive
integer weights), voter `i` and misreport `p'_i ∈ Δ(m−1)`, `u_i(B^F(P, ω)) ≥
u_i(B^F((p'_i, P_{−i}), ω))`, for every tie-breaking of the `Ω_{i,j}` on either profile. -/
theorem corollary_5_weighted_mp_truthful (F : ℕ → ℕ → ℝ → ℝ) (hF : IsPhantomFamily F)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m) (ω : Fin n → ℕ)
    (hω : ∀ i, 1 ≤ ω i) (i : Fin n) (p' : stdSimplex ℝ (Fin m))
    (σ σ' : Fin m → Equiv.Perm (Fin n)) (hσ : IsVoteOrder P σ)
    (hσ' : IsVoteOrder (Function.update P i p') σ') (a a' : Fin m → ℝ)
    (ha : IsWeightedMPOutput F P ω σ a)
    (ha' : IsWeightedMPOutput F (Function.update P i p') ω σ' a') :
    utility P i a' ≤ utility P i a := by sorry

end BudgetWelfare
