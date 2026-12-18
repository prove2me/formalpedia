-- Prove2me | Theorems.hex_d2.hex_07.Thm_CarbonPricingTraffic_lemma_3_3_cost_profit_translation
-- name    : CarbonPricingTraffic.lemma_3_3_cost_profit_translation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:30:14.21299+00:00
-- url     : https://prove2.me/theorems/d207202e-f1ae-5d6a-888c-d039595e6004
-- title:
--   Lemma 3.3 (proof): profit and cost Bimatrix instances have the same Nash equilibria
-- statement:
--   This is the reduction step between the profit and cost versions of the Bimatrix problem, used in the proof of the PPAD-hardness of Wardrop equilibria (Lemma 3.3).
--
--   Let $A,B\in\mathbb R^{n\times n}$ and write $\Delta_n=\{x\in\mathbb R^n_{\ge0}:\sum_k x_k=1\}$ for the set of mixed strategies. Put $\hat A:=\mathbf 1_{n\times n}-A$ and $\hat B:=\mathbf 1_{n\times n}-B$. Then:
--
--   1. if all entries of $A$ (resp. $B$) lie in $[0,1]$, so do all entries of $\hat A$ (resp. $\hat B$);
--   2. for $x,y\in\Delta_n$, the profile $(x,y)$ is a mixed Nash equilibrium of the profit-maximization instance $(A,B)$, i.e.
--   $$
--   x'^{\top}Ay\le x^{\top}Ay\quad\text{and}\quad x^{\top}By'\le x^{\top}By\qquad\text{for all }x',y'\in\Delta_n,
--   $$
--   if and only if it is a mixed Nash equilibrium of the cost-minimization instance $(\hat A,\hat B)$, i.e.
--   $$
--   x^{\top}\hat Ay\le x'^{\top}\hat Ay\quad\text{and}\quad x^{\top}\hat By\le x^{\top}\hat By'\qquad\text{for all }x',y'\in\Delta_n.
--   $$
--
--   This shows that the complexity of Bimatrix does not depend on whether the players maximize payoffs or minimize costs, so the PPAD-completeness result of Chen et al. transfers to the cost-minimization version used in the reduction to Wardrop equilibria.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 3.3, pp. 17-18 (translation A -> 1 - A)

import Mathlib

namespace CarbonPricingTraffic

/-- **Lemma 3.3, cost/profit translation** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Lemma 3.3, pp. 17-18). For a Bimatrix
instance `A, B ∈ [0,1]^{n×n}`, set `Â := 1_{n×n} - A` and `B̂ := 1_{n×n} - B`. Then `Â, B̂` are again
matrices with entries in `[0,1]`, and a mixed profile `(x, y)` is a mixed Nash equilibrium of the
profit-maximization instance `(A, B)` if and only if it is a mixed Nash equilibrium of the
cost-minimization instance `(Â, B̂)`. -/
theorem lemma_3_3_cost_profit_translation (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    let Ah : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => 1 - A k l
    let Bh : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => 1 - B k l
    ((∀ k l, A k l ∈ Set.Icc (0 : ℝ) 1) → ∀ k l, Ah k l ∈ Set.Icc (0 : ℝ) 1) ∧
    ((∀ k l, B k l ∈ Set.Icc (0 : ℝ) 1) → ∀ k l, Bh k l ∈ Set.Icc (0 : ℝ) 1) ∧
    (((∀ x' ∈ stdSimplex ℝ (Fin n), x' ⬝ᵥ A.mulVec y ≤ x ⬝ᵥ A.mulVec y) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ B.mulVec y' ≤ x ⬝ᵥ B.mulVec y)) ↔
     ((∀ x' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ Ah.mulVec y ≤ x' ⬝ᵥ Ah.mulVec y) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ Bh.mulVec y ≤ x ⬝ᵥ Bh.mulVec y'))) := by sorry

end CarbonPricingTraffic
