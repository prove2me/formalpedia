-- Prove2me | Theorems.hex_ca.hex_b4.Thm_DelegUnique_ircp_affine_invariance
-- name    : DelegUnique.ircp_affine_invariance
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:28.895808+00:00
-- url     : https://prove2.me/theorems/cab4db49-8ce2-53fd-978a-d32550c699e3
-- title:
--   Section 3, p. 13 — IRCP is invariant under affine equivalence
-- statement:
--   For finite games $G = (A, u)$ and $H = (A, v)$ with $v_i(a) = \gamma_i(u_i(a) + \beta_i)$, $\gamma_i > 0$, $\beta_i \in \mathbb R$: $\mathrm{IRCP}(G) = \mathrm{IRCP}(H)$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 3, p. 13

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **IRCP is invariant under affine equivalence** (arXiv:2602.21470v1, Section 3, p. 13). If
`v_i = γ_i (u_i + β_i)` with `γ_i > 0` and constants `β_i`, then `IRCP(G) = IRCP(H)`. -/
theorem ircp_affine_invariance {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u v : ι → (∀ i, A i) → ℝ) (h : AffEquiv u v) : IRCP u = IRCP v := by sorry

end DelegUnique
