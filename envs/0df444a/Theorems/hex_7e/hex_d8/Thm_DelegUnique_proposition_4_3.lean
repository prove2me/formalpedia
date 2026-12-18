-- Prove2me | Theorems.hex_7e.hex_d8.Thm_DelegUnique_proposition_4_3
-- name    : DelegUnique.proposition_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:21.25959+00:00
-- url     : https://prove2.me/theorems/7ed8d330-d83d-5e18-b87e-11559b1894d0
-- title:
--   Proposition 4.3 (corrected: the 2×2 case of 'if' needs a non-indifferent induced game) — quasi-strict Nash equilibria that are extreme points of CCE(G)
-- statement:
--   Let $\nu = \nu_1 \times \cdots \times \nu_n$ be a quasi-strict Nash equilibrium of a finite game $G$.
--   (only if, as printed) If $\nu$ is an extreme point of $\mathrm{CCE}(G)$, then $\nu$ is pure, or exactly two players randomize and each randomizes over two actions.
--   (if, corrected) If $\nu$ is pure, or exactly two players $i \ne j$ randomize over two actions each (the others play pure actions $a_0$) and in the induced $2 \times 2$ game neither $i$ nor $j$ is indifferent between its two support actions against every support action of the other, then $\nu$ is an extreme point of $\mathrm{CCE}(G)$. Standing assumption of the paper (p. 7): every player has at least two actions, $|A_i| \ge 2$.
--
--   Differences from the source:
--   - correction: (if) every quasi-strict Nash equilibrium in which exactly two players randomize over two actions each is extreme in CCE(G) → the 2×2 branch of 'if' assumes the induced 2 × 2 game is non-indifferent (IsNonIndifferent); reason: the printed 'if' is false: n = 2, A_1 = A_2 = {x, y}, u ≡ 0; the uniform product is a quasi-strict Nash equilibrium (no action lies outside the supports) with two players mixing over two actions, but CCE(G) = Δ(A) and it is the midpoint of ½(δ_xx + δ_yy) and ½(δ_xy + δ_yx). The proof's citation (a mixed Nash equilibrium of a 2 × 2 game is extreme in CE) fails exactly when a mixing player is totally indifferent; the premise excludes only those induced games
--   - encoding: players N = {1, …, n}, finite action sets A_i, utilities u_i : A → ℝ → any finite type ι of players, finite types A i, u : ι → (∀ i, A i) → ℝ; (a'_i, a_{-i}) is Function.update a i a'_i; reason: labelling only; an empty player set gives only trivial instances
--   - encoding: Δ(A), the probability simplex → nonnegative real functions on A summing to one (IsDist); reason: the same objects
--   - encoding: extreme point of the convex set CCE(G) → Mathlib Set.extremePoints ℝ (CCE u) in the space of functions on A; reason: not a proper convex combination of two points of the set, as on p. 25
--   - encoding: 'exactly two players randomize and each randomizes over two actions' → i ≠ j with |supp ν_i| = |supp ν_j| = 2 and every other ν_k a point mass; reason: the same condition
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Proposition 4.3, p. 25; proof in Appendix C, pp. 40–41

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_18.hex_b1.Def_DelegUnique_inducedGame

namespace DelegUnique

open Classical in
/-- **Proposition 4.3** (arXiv:2602.21470v1, p. 25; proof in Appendix C, pp. 40–41), with the "if"
direction corrected. Let `ν` be a quasi-strict Nash equilibrium.
(only if, as printed) If `ν_1 × ⋯ × ν_n` is an extreme point of `CCE(G)`, then `ν` is pure, or
exactly two players randomize and each randomizes over two actions.
(if, corrected) If `ν` is pure, or exactly two players `i ≠ j` randomize over two actions each and
in the induced `2 × 2` game neither of them is indifferent between its two support actions against
every support action of the other, then `ν_1 × ⋯ × ν_n` is an extreme point of `CCE(G)`. -/
theorem proposition_4_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (ν : ∀ i, A i → ℝ) (hν : IsQuasiStrictNE u ν) :
    (productDist ν ∈ Set.extremePoints ℝ (CCE u) →
        (∀ i, IsPureLottery (ν i)) ∨
          ∃ i j : ι, i ≠ j ∧ supportCard (ν i) = 2 ∧ supportCard (ν j) = 2 ∧
            ∀ k, k ≠ i → k ≠ j → IsPureLottery (ν k)) ∧
      (((∀ i, IsPureLottery (ν i)) ∨
          ∃ i j : ι, i ≠ j ∧ supportCard (ν i) = 2 ∧ supportCard (ν j) = 2 ∧
            ∃ a₀ : ∀ k, A k, (∀ k, k ≠ i → k ≠ j → ν k = pureLottery (a₀ k)) ∧
              IsNonIndifferent (inducedGame u {i, j} ν a₀)) →
        productDist ν ∈ Set.extremePoints ℝ (CCE u)) := by sorry

end DelegUnique
