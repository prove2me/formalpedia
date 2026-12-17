-- Prove2me | Theorems.hex_a9.hex_75.Thm_FrictionAuction_proposition_E_1
-- name    : FrictionAuction.proposition_E_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:26.453601+00:00
-- url     : https://prove2.me/theorems/a975f21f-034b-5225-8c45-670e3a5b6e50
-- title:
--   Proposition E.1 — additive valuations: every direction supported on X* satisfies (LSC)
-- statement:
--   Suppose that each buyer $i$ has an additive valuation, $v_i(x)=\sum_jv_{ij}x_j$ on $[0,s]_{\mathbb Z}$ with $(v_{ij})_j\in\mathbb R^M_+$. Then for every price vector $p\in\mathbb R^M_+$, any direction $d\in\mathbb R^M_+$ with $\operatorname{supp}^+(d)=X^*$ (the minimal maximally over-demanded set at $p$) satisfies (LSC).
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - reading: the current price vector p (Section 4 fixes the price of the current iteration of Algorithm 1) → every price vector p ∈ R^M_+; reason: the results hold at a fixed but arbitrary price; Algorithm 2 takes any price as input and no property of the run is used
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition E.1, p. 38

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1

namespace FrictionAuction

/-- **Proposition E.1** (Oki and Sato, arXiv:2604.10563v3, Proposition E.1, p. 38). Suppose that
each buyer has an additive valuation, `v_i(x) = ∑_j v_ij x_j` on `[0, s]_ℤ` with
`(v_ij)_j ∈ ℝ^M_+`. Then for every price vector `p ∈ ℝ^M_+`, any direction `d ∈ ℝ^M_+` with
`supp⁺(d) = X*` (the minimal maximally over-demanded set at `p`) satisfies (LSC). -/
theorem proposition_E_1 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (hadd : ∀ i : N, ∃ a : M → ℝ, (∀ j, 0 ≤ a j) ∧
      ∀ x ∈ box mk.s, mk.v i x = ∑ j, a j * (x j : ℝ))
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (d : M → ℝ) (hd : ∀ j, 0 ≤ d j)
    (hX : IsMinMaxOverDemanded mk p (posSupp d)) :
    LSC mk p d := by sorry

end FrictionAuction
