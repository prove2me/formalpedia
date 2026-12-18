-- Prove2me | Theorems.hex_a1.hex_49.Thm_DelegUnique_proposition_5_1
-- name    : DelegUnique.proposition_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:32.630212+00:00
-- url     : https://prove2.me/theorems/a1498080-0319-5679-b005-2ba64396b316
-- title:
--   Proposition 5.1 — generically, a non-singleton IRCP strictly contains conv[NE]
-- statement:
--   For fixed finite players and action sets, the set of games $u \in \mathbb R^{A \times N}$ such that $\mathrm{IRCP}(G)$ is not a singleton and $\mathrm{conv}[\mathrm{NE}(G)]$ is not a proper subset of $\mathrm{IRCP}(G)$ is nowhere dense and has Lebesgue measure zero. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - encoding: 'for a generic game G, if IRCP(G) is not a singleton then conv[NE(G)] ⊊ IRCP(G)' → the set of violating u is IsNowhereDense and has volume 0; reason: the definition of 'generic' on p. 28
--   - encoding: ℝ^{A×N} with Lebesgue measure → ι → (∀ i, A i) → ℝ with the product topology and the product Lebesgue measure (volume); reason: the same space and measure
--   - encoding: conv[NE(G)], the convex hull in Δ(A) → convexHull ℝ (NE u) in the space of functions on A; reason: Δ(A) is convex, so the hull is the same set
--   - encoding: IRCP level max_{ν∈Δ(A_i)} min_{a_{-i}} ∑ ν(a_i) u_i(a_i, a_{-i}) → every level c that some ν ∈ Δ(A_i) guarantees against all pure a_{-i} is at most i's expected utility; reason: equivalent: in a finite game the max–min is the largest guaranteed level
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Proposition 5.1, p. 28

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
open MeasureTheory

namespace DelegUnique

/-- **Proposition 5.1** (arXiv:2602.21470v1, p. 28). For fixed finite players and action sets, the
set of games `u ∈ ℝ^{A × N}` for which `IRCP(G)` is not a singleton but `conv[NE(G)]` is not a
proper subset of `IRCP(G)` is nowhere dense and has Lebesgue measure zero. -/
theorem proposition_5_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i)) :
    IsNowhereDense {u : ι → (∀ i, A i) → ℝ |
        (¬ ∃ μ : (∀ i, A i) → ℝ, IRCP u = {μ}) ∧ ¬ (convexHull ℝ (NE u) ⊂ IRCP u)} ∧
      volume {u : ι → (∀ i, A i) → ℝ |
        (¬ ∃ μ : (∀ i, A i) → ℝ, IRCP u = {μ}) ∧ ¬ (convexHull ℝ (NE u) ⊂ IRCP u)} = 0 := by sorry

end DelegUnique
