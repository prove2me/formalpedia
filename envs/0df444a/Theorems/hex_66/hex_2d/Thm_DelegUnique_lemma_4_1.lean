-- Prove2me | Theorems.hex_66.hex_2d.Thm_DelegUnique_lemma_4_1
-- name    : DelegUnique.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:22.613595+00:00
-- url     : https://prove2.me/theorems/662dd296-2379-59d9-b2a8-5a2fb4222a53
-- title:
--   Lemma 4.1 — CCE(G) consists of the distributions that are IRCP of every strategically equivalent game
-- statement:
--   For every finite game $G$ and every distribution $\mu \in \Delta(A)$: $\mu \in \mathrm{CCE}(G)$ if and only if $\mu \in \mathrm{IRCP}(H)$ for every game $H$ strategically equivalent to $G$ (all $\gamma_i > 0$ and all $\beta_i$). Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
--   - encoding: β_i : A_{-i} → ℝ → β i a function of (j : {j // j ≠ i}) → A j; reason: A_{-i} = ∏_{j≠i} A_j literally
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Lemma 4.1, p. 17

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame

namespace DelegUnique

/-- **Lemma 4.1** (arXiv:2602.21470v1, p. 17). A distribution `μ ∈ Δ(A)` belongs to `CCE(G)` if and
only if `μ ∈ IRCP(H)` for every game `H` strategically equivalent to `G`. -/
theorem lemma_4_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (hμ : IsDist μ) :
    μ ∈ CCE u ↔ ∀ v : ι → (∀ i, A i) → ℝ, StratEquiv u v → μ ∈ IRCP v := by sorry

end DelegUnique
