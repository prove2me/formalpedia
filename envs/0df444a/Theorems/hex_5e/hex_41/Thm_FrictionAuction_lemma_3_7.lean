-- Prove2me | Theorems.hex_5e.hex_41.Thm_FrictionAuction_lemma_3_7
-- name    : FrictionAuction.lemma_3_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:25.725106+00:00
-- url     : https://prove2.me/theorems/5e412c60-7f18-56b9-94b6-466a5f91a702
-- title:
--   Lemma 3.7 — a small move along d shrinks D_i and Ď_i
-- statement:
--   For every price vector $p\in\mathbb R^M_+$ and any direction $d\in\mathbb R^M_+$ there is $\delta>0$ such that for all $\varepsilon\in(0,\delta)$ and each buyer $i$: $D_i(p+\varepsilon d)\subseteq D_i(p)$ and $\check D_i(p+\varepsilon d)\subseteq\check D_i(p)$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Lemma 3.7, p. 11

import Mathlib
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

namespace FrictionAuction

/-- **Lemma 3.7** (Oki and Sato, arXiv:2604.10563v3, Lemma 3.7, p. 11). For any price vector
`p ∈ ℝ^M_+` and any direction `d ∈ ℝ^M_+` there is `δ > 0` such that for all `ε ∈ (0, δ)` and
each buyer `i`, `D_i(p + εd) ⊆ D_i(p)` and `Ď_i(p + εd) ⊆ Ď_i(p)`. -/
theorem lemma_3_7 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hd : ∀ j, 0 ≤ d j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ i : N,
      demand mk i (p + ε • d) ⊆ demand mk i p ∧ minDemand mk i (p + ε • d) ⊆ minDemand mk i p := by sorry

end FrictionAuction
