-- Prove2me | Theorems.hex_c8.hex_71.Thm_FrictionAuction_theorem_4_4
-- name    : FrictionAuction.theorem_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:35:42.284186+00:00
-- url     : https://prove2.me/theorems/c8718d0f-e1c6-517c-8284-bbac9712dbe6
-- title:
--   Theorem 4.4 — the direction of Algorithm 2 satisfies (LSC)
-- statement:
--   For every price vector $p\in\mathbb R^M_+$, the direction $d^*$ returned by Algorithm 2 at $p$ satisfies (LSC) at $p$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: γ (or ε in Section 7.2) a sufficiently small positive constant with comparisons a₁ + γb₁ > a₂ + γb₂ iff a₁ > a₂ or (a₁ = a₂ and b₁ > b₂) → a + γb is toLex (a, b) in ℝ ×ₗ ℝ (lexicographic order, componentwise addition); dual variables are (ℝ ×ₗ ℝ)-valued; reason: p. 15 defines every comparison involving γ lexicographically and Algorithm 2 represents a + γb by the pair (a, b) (p. 16); this is that model
--   - reading: the current price vector p (Section 4 fixes the price of the current iteration of Algorithm 1) → every price vector p ∈ R^M_+; reason: the results hold at a fixed but arbitrary price; Algorithm 2 takes any price as input and no property of the run is used
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 4.4, p. 16

import Mathlib
import Definitions.hex_fb.hex_2f.Def_FrictionAuction_Algorithm1
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Theorem 4.4** (Oki and Sato, arXiv:2604.10563v3, Theorem 4.4, p. 16). The direction `d*`
returned by Algorithm 2 satisfies (LSC).

For every price vector `p ∈ ℝ^M_+` and every output `(X*, d*)` of Algorithm 2 at `p`, `d*`
satisfies (LSC) at `p`. -/
theorem theorem_4_4 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (X : Finset M) (d : M → ℝ) (hd : IsAlg2Output mk p X d) :
    LSC mk p d := by sorry

end FrictionAuction
