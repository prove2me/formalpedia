-- Prove2me | Theorems.hex_4b.hex_d0.Thm_BudgetWelfare_proposition_12_weighted_eq_duplicated
-- name    : BudgetWelfare.proposition_12_weighted_eq_duplicated
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:37.580122+00:00
-- url     : https://prove2.me/theorems/4bd0f28a-f9a2-5009-9b20-278e218d37bd
-- title:
--   Proposition 12 — the weighted moving-phantom mechanism equals the unweighted one on the duplicated profile
-- statement:
--   **Proposition 12.** For any weighted profile $P$ with weights $\omega$ (positive integers), the weighted phantom mechanism $B^F$ induced by a family of phantom systems $F$ returns the output of the unweighted moving-phantom mechanism $A^F$ on $\mathcal P(P,\omega)$: $B^F(P,\omega) = A^F(\mathcal P(P,\omega))$.
--
--   Stated as: for every tie-breaking of the $\Omega_{i,j}$, an allocation is an output of $B^F$ at a time of normalization for $(P,\omega)$ if and only if it is an output of $A^F$ (phantom system $F_b$, $b = \sum_i \omega_i$) at a time of normalization for $\mathcal P(P,\omega)$.
--
--   Differences from the source:
--   - encoding: B^F(P, ω) = A^F(P(P, ω)) → the sets of normalization-time outputs of B^F on (P, ω) and of F_b on P(P, ω) coincide, for every tie-breaking order σ of the Ω_{i,j}; reason: each set is the singleton of the mechanism's outcome (existence and uniqueness cited from Freeman et al.); the statement covers every tie-breaking
--   - encoding: P(P, ω): each voter i duplicated ω_i times → dupProfile: the copies listed voter by voter; reason: the paper fixes no order; moving-phantom outputs do not depend on the order of the voters
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: weights ω_i ∈ ℕ → `ω : Fin n → ℕ` with `1 ≤ ω i`; reason: the paper's ℕ is {1, 2, …} (α⋆(n) and phantom systems with f_k(1) ≥ 1 − k/n are stated for every n ∈ ℕ, and [n]_0 = {0} ∪ [n] is introduced separately), so every printed weight is positive
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 12, p. 42 (PDF p. 43)

import Mathlib
import Definitions.hex_2a.hex_7a.Def_BudgetWelfare_Weighted

namespace BudgetWelfare

/-- **Proposition 12** (arXiv:2602.23027v2, p. 42, PDF p. 43): for any weighted profile `P` with
(positive integer) weights `ω`, the weighted moving-phantom mechanism `B^F` induced by a family of
phantom systems `F` returns the output of the unweighted moving-phantom mechanism `A^F` on
`P(P, ω)`: `B^F(P, ω) = A^F(P(P, ω))`.

Stated as: for every tie-breaking order `σ` defining the `Ω_{i,j}`, the allocations that `B^F`
outputs at a time of normalization are exactly those that `A^F` outputs on `P(P, ω)` at a time of
normalization (each is the singleton of the mechanism's unique outcome). -/
theorem proposition_12_weighted_eq_duplicated (F : ℕ → ℕ → ℝ → ℝ) (hF : IsPhantomFamily F)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m) (ω : Fin n → ℕ)
    (hω : ∀ i, 1 ≤ ω i) (σ : Fin m → Equiv.Perm (Fin n)) (hσ : IsVoteOrder P σ)
    (a : Fin m → ℝ) :
    IsWeightedMPOutput F P ω σ a ↔ IsMPOutput (F (∑ i, ω i)) (dupProfile P ω) a := by sorry

end BudgetWelfare
