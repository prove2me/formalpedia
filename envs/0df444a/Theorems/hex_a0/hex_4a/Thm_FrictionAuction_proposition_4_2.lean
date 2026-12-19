-- Prove2me | Theorems.hex_a0.hex_4a.Thm_FrictionAuction_proposition_4_2
-- name    : FrictionAuction.proposition_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:52.272472+00:00
-- url     : https://prove2.me/theorems/a04a1118-6e38-56d3-b870-24cb16869298
-- title:
--   Proposition 4.2 — separable case: d*_j = 1/β_j on X* satisfies (LSC)
-- statement:
--   Under Assumption 4.1 ($q'_{ij}(p_j)=\alpha_i\beta_j$ for all $i$, $j$, $p_j\ge0$, with $\alpha\in\mathbb R^N_{++}$, $\beta\in\mathbb R^M_{++}$), let $p\in\mathbb R^M_+$, $X^*$ the minimal maximally over-demanded set at $p$, and $d^*_j=1/\beta_j$ for $j\in X^*$, $d^*_j=0$ for $j\in M\setminus X^*$. Then $d^*$ satisfies (LSC) at $p$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - reading: the current price vector p (Section 4 fixes the price of the current iteration of Algorithm 1) → every price vector p ∈ R^M_+; reason: the results hold at a fixed but arbitrary price; Algorithm 2 takes any price as input and no property of the run is used
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition 4.2, p. 14

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1

namespace FrictionAuction

/-- **Proposition 4.2** (Oki and Sato, arXiv:2604.10563v3, Proposition 4.2, p. 14). Under
Assumption 4.1 (`q'_ij(p_j) = α_i β_j` with `α ∈ ℝ^N_{++}`, `β ∈ ℝ^M_{++}`), let `p ∈ ℝ^M_+`, `X*`
the minimal maximally over-demanded set at `p`, and `d*_j = 1/β_j` for `j ∈ X*`, `d*_j = 0` for
`j ∈ M ∖ X*`. Then `d*` satisfies (LSC) at `p`. -/
theorem proposition_4_2 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (α : N → ℝ) (β : M → ℝ) (hA : Assumption41 mk α β) (p : M → ℝ) (hp : ∀ j, 0 ≤ p j)
    (Xs : Finset M) (hXs : IsMinMaxOverDemanded mk p Xs) :
    LSC mk p (fun j => if j ∈ Xs then 1 / β j else 0) := by sorry

end FrictionAuction
