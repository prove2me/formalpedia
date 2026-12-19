-- Prove2me | Theorems.hex_6a.hex_9b.Thm_DelegUnique_inclusion_chain
-- name    : DelegUnique.inclusion_chain
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:18.866639+00:00
-- url     : https://prove2.me/theorems/6a9b3677-d03b-5fb1-9e33-4b45a4b90c99
-- title:
--   Section 2, p. 9 — NE ⊆ CE ⊆ CCE ⊆ IRCP, and product distributions in CCE are Nash equilibria
-- statement:
--   For every finite game $G$: $\mathrm{NE}(G) \subseteq \mathrm{CE}(G) \subseteq \mathrm{CCE}(G) \subseteq \mathrm{IRCP}(G)$, and every product distribution $\nu_1 \times \cdots \times \nu_n$ of mixed strategies that lies in $\mathrm{CCE}(G)$ is a Nash equilibrium. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
--   - encoding: NE(G), the Nash equilibria → the product distributions in Δ(A) of mixed-strategy profiles with no profitable unilateral pure deviation; reason: so that NE(G) is a subset of Δ(A), as in the paper's chain
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 2, p. 9

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE

namespace DelegUnique

/-- **Inclusion chain** (arXiv:2602.21470v1, Section 2, p. 9). `NE(G) ⊆ CE(G) ⊆ CCE(G) ⊆ IRCP(G)`,
and every product distribution `ν_1 × ⋯ × ν_n` in `CCE(G)` is a Nash equilibrium. -/
theorem inclusion_chain {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    NE u ⊆ CE u ∧ CE u ⊆ CCE u ∧ CCE u ⊆ IRCP u ∧
      ∀ ν : ∀ i, A i → ℝ, IsMixedProfile ν → productDist ν ∈ CCE u → productDist ν ∈ NE u := by sorry

end DelegUnique
