-- Prove2me | Theorems.hex_b5.hex_cc.Thm_DelegUnique_proposition_4_2
-- name    : DelegUnique.proposition_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:13.78259+00:00
-- url     : https://prove2.me/theorems/b5cc9843-53aa-55bd-9571-b8c6ec601a0a
-- title:
--   Proposition 4.2 — a unique CCE is a pure Nash equilibrium or a 2×2 randomization of matching-pennies type
-- statement:
--   For every finite game $G$ with $\mathrm{CCE}(G) = \{\mu\}$: $\mu = \nu_1 \times \cdots \times \nu_n$ is a Nash equilibrium, and either every $\nu_i$ is a point mass, or exactly two players $i \ne j$ randomize, each over two actions (every other player $k$ plays a pure action $a_0(k)$), and the induced $2 \times 2$ game of $i$ and $j$ on $\mathrm{supp}\,\nu_i \times \mathrm{supp}\,\nu_j$ (others fixed at $a_0$) is of matching-pennies type. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: a unique X (that is pure) → X(G) = {μ} (resp. X(G) = {δ_{a*}}) as sets of distributions; reason: 'unique' means a singleton set (p. 9)
--   - encoding: 'exactly 2 players mix over 2 actions each, and the induced 2 × 2 game' → i ≠ j with |supp ν_i| = |supp ν_j| = 2, every other ν_k the point mass at a₀ k, and inducedGame u {i, j} ν a₀; reason: the paper's induced game (pp. 26, 40) with players i, j, action sets the supports and the others fixed
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Proposition 4.2, p. 24; proof p. 26

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_18.hex_b1.Def_DelegUnique_inducedGame

namespace DelegUnique

open Classical in
/-- **Proposition 4.2** (arXiv:2602.21470v1, p. 24; proof p. 26). If `CCE(G) = {μ}`, then `μ` is a
Nash equilibrium `ν_1 × ⋯ × ν_n` and either every `ν_i` is pure, or exactly two players `i ≠ j`
mix, each over two actions (every other player `k` plays the pure action `a₀ k`), and the induced
`2 × 2` game of `i` and `j` on `supp ν_i × supp ν_j` is of matching-pennies type. -/
theorem proposition_4_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (hμ : CCE u = {μ}) :
    ∃ ν : ∀ i, A i → ℝ, IsMixedProfile ν ∧ μ = productDist ν ∧ μ ∈ NE u ∧
      ((∀ i, IsPureLottery (ν i)) ∨
        ∃ i j : ι, i ≠ j ∧ supportCard (ν i) = 2 ∧ supportCard (ν j) = 2 ∧
          ∃ a₀ : ∀ k, A k, (∀ k, k ≠ i → k ≠ j → ν k = pureLottery (a₀ k)) ∧
            IsMatchingPenniesType (inducedGame u {i, j} ν a₀)) := by sorry

end DelegUnique
