-- Prove2me | Theorems.hex_99.hex_2f.Thm_CarbonPricingTraffic_lemma_3_3_nash_existence
-- name    : CarbonPricingTraffic.lemma_3_3_nash_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:01:34.764619+00:00
-- url     : https://prove2.me/theorems/992f4339-ab4d-511d-a04c-eab7ee8b00f2
-- title:
--   Every bimatrix game has a mixed Nash equilibrium (via the Lemma 3.3 network)
-- statement:
--   Let $A,B\in\mathbb R^{n\times n}$ with $n\ge1$ be the cost matrices of a two-player Bimatrix game, and let $\Delta_n=\{x\in\mathbb R^n_{\ge0}:\sum_kx_k=1\}$ be the set of mixed strategies. Then there is a mixed Nash equilibrium $(x^*,y^*)\in\Delta_n\times\Delta_n$ of the cost-minimization game:
--   $$
--   (x^*)^\top Ay^*\le x^\top Ay^*\quad\text{and}\quad (x^*)^\top By^*\le (x^*)^\top By\qquad\text{for all }x,y\in\Delta_n .
--   $$
--
--   This is Nash's existence theorem for bimatrix games. Here it follows from the paper's own tools. The reduction in the proof of Lemma 3.3 turns the game into a routing network with two unit-demand commodities on $n$ parallel edges each, with linear travel times, in which Wardrop equilibria are exactly the mixed Nash equilibria. Since linear travel times are continuous, a Wardrop equilibrium exists (Section 3.1, via Browder's theorem). The statement illustrates why the PPAD-hardness of Lemma 3.3 concerns a total search problem: a solution always exists.
-- source:
--   Corollary of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.3 and its proof (pp. 17-18) and the existence of Wardrop equilibria for continuous costs (Section 3.1, p. 10)

import Mathlib

namespace CarbonPricingTraffic

/-- **Existence of mixed Nash equilibria via Wardrop equilibria** (corollary of Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 3.3 and its
proof, pp. 17-18, together with the existence of Wardrop equilibria for continuous costs, Section 3.1,
p. 10). Every cost-minimization Bimatrix game `(A, B)` with `n ≥ 1` pure strategies per player has
a mixed Nash equilibrium `(x*, y*)`: `(x*)ᵀ A y* ≤ xᵀ A y*` and `(x*)ᵀ B y* ≤ (x*)ᵀ B y` for all mixed
strategies `x, y`. -/
theorem lemma_3_3_nash_existence (n : ℕ) [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ x ∈ stdSimplex ℝ (Fin n), ∃ y ∈ stdSimplex ℝ (Fin n),
      (∀ x' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ (A.mulVec y) ≤ x' ⬝ᵥ (A.mulVec y)) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), (Matrix.vecMul x B) ⬝ᵥ y ≤ (Matrix.vecMul x B) ⬝ᵥ y') := by sorry

end CarbonPricingTraffic
