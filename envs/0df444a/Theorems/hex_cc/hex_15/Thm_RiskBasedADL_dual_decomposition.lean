-- Prove2me | Theorems.hex_cc.hex_15.Thm_RiskBasedADL_dual_decomposition
-- name    : RiskBasedADL.dual_decomposition
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:10.534614+00:00
-- url     : https://prove2.me/theorems/cc15721f-22a9-5a09-8b51-fca2f6c4bb6f
-- title:
--   Proposition 3.4 — dual decomposition: existence, optimality iff cleared best responses, supergradients of $g$
-- statement:
--   Under Assumptions 3.1–3.3:
--   1. The feasible set $X$ is convex, the objective $\mathbb E[L(x,p_T)]$ is convex on $X$, and (15) has an optimal allocation.
--   2. An allocation $x^\star\in(\mathbb R^d)^n$ is optimal iff some $\lambda^\star\in\mathbb R^d$ has $x^\star_i\in X_i(\lambda^\star)$ for all $i$ and $\sum_ix^\star_i=Q$.
--   3. Any such $\lambda^\star$ maximizes the dual function $g$. For every $\lambda$, the supergradient set is $\partial g(\lambda)=\{\sum_ix_i-Q : x_i\in X_i(\lambda)\ \forall i\}$ (20).
--
--   Differences from the source:
--   - encoding: "the program (15) is convex" → X is convex and the objective is convex on X; reason: the meaning of a convex program
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition 3.4, p. 21

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition 3.4** (Dual decomposition; arXiv:2603.15963v2, Proposition 3.4, p. 21). Let Assumptions 3.1–3.3
hold. Then: (i) the program (15) is convex and admits an optimal allocation. (ii) An allocation
`x⋆ ∈ (ℝᵈ)ⁿ` is optimal iff there is `λ⋆ ∈ ℝᵈ` with `x⋆ᵢ ∈ Xᵢ(λ⋆)` for all `i` and
`∑ᵢ x⋆ᵢ = Q`. (iii) Any such `λ⋆` maximizes the dual function `g`, which for every `λ` has
supergradient set `∂g(λ) = {∑ᵢ xᵢ − Q : xᵢ ∈ Xᵢ(λ) ∀ i}` (20).

**Formalization Note** "(15) is convex": the feasible set is convex and the objective is convex
on it. `∂g(λ)` is the superdifferential of the concave function `g`. -/
theorem dual_decomposition {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h33 : MultiAssetModel.Assumption33 P pT) :
    (Convex ℝ M.feasible ∧ ConvexOn ℝ M.feasible (M.objective P pT) ∧
      ∃ x, M.IsOptimal P pT x) ∧
    (∀ xs : Fin n → Fin d → ℝ, M.IsOptimal P pT xs ↔
      ∃ lam : Fin d → ℝ, (∀ i, xs i ∈ M.bestResp P pT i lam) ∧ ∑ i, xs i = M.Q) ∧
    (∀ lam : Fin d → ℝ,
      (∃ xs : Fin n → Fin d → ℝ, (∀ i, xs i ∈ M.bestResp P pT i lam) ∧ ∑ i, xs i = M.Q) →
        ∀ mu : Fin d → ℝ, M.dualFn P pT mu ≤ M.dualFn P pT lam) ∧
    ∀ lam : Fin d → ℝ, superdiff (M.dualFn P pT) lam =
      {s | ∃ xs : Fin n → Fin d → ℝ, (∀ i, xs i ∈ M.bestResp P pT i lam) ∧ s = ∑ i, xs i - M.Q} := by sorry

end RiskBasedADL
