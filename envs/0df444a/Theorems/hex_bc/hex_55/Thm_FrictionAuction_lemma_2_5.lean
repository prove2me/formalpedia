-- Prove2me | Theorems.hex_bc.hex_55.Thm_FrictionAuction_lemma_2_5
-- name    : FrictionAuction.lemma_2_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:39.646487+00:00
-- url     : https://prove2.me/theorems/bc555dbe-96ea-5422-b557-c9832c7d893f
-- title:
--   Lemma 2.5 — equilibrium prices are those with no over- or under-demanded set
-- statement:
--   For every price vector $p\in\mathbb R^M_+$: $p$ is an equilibrium price vector if and only if no set is over-demanded ($O(X;p)\le0$ for all $X\subseteq M$) and no set is under-demanded ($U(X;p)\ge0$ for all $X\subseteq M$).
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Lemma 2.5, p. 8

import Mathlib
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

namespace FrictionAuction

/-- **Lemma 2.5** (Oki and Sato, arXiv:2604.10563v3, Lemma 2.5, p. 8). `p` is an equilibrium
price vector if and only if no set is over- or under-demanded at `p`.

For every price vector `p ∈ ℝ^M_+`: `p` is an equilibrium price vector iff `O(X; p) ≤ 0` and
`U(X; p) ≥ 0` for every `X ⊆ M`. -/
theorem lemma_2_5 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) :
    IsEquilibriumPrice mk p ↔
      (∀ X : Finset M, overDemand mk X p ≤ 0) ∧ (∀ X : Finset M, 0 ≤ underDemand mk X p) := by sorry

end FrictionAuction
