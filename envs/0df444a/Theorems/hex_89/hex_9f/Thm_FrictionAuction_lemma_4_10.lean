-- Prove2me | Theorems.hex_89.hex_9f.Thm_FrictionAuction_lemma_4_10
-- name    : FrictionAuction.lemma_4_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:36:04.757366+00:00
-- url     : https://prove2.me/theorems/899f7b6f-607c-5d43-a27e-58a69bf671d9
-- title:
--   Lemma 4.10 — z*|_{X*} is the minimal Lyapunov minimizer of the virtual market on X*
-- statement:
--   Let $p\in\mathbb R^M_+$, $X^*$ the minimal maximally over-demanded set at $p$ and $z^*$ the minimal solution of (D2). The restriction $z^*|_{X^*}$ is the unique minimal solution of
--   $\min_{z'\ge0}\ \sum_{i\in N}\max_{y_i\in[0,s]^{X^*}_{\mathbb Z}}\big(\tilde v_i(y_i)-\sum_{j\in X^*}z'_jy_{ij}\big)+\sum_{j\in X^*}s_jz'_j$, where $\tilde v_i(y)=\sum_{j\in X^*}w_{ij}y_j$ if $y\in P(\tilde\rho_i)$ and $-\infty$ otherwise.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: γ (or ε in Section 7.2) a sufficiently small positive constant with comparisons a₁ + γb₁ > a₂ + γb₂ iff a₁ > a₂ or (a₁ = a₂ and b₁ > b₂) → a + γb is toLex (a, b) in ℝ ×ₗ ℝ (lexicographic order, componentwise addition); dual variables are (ℝ ×ₗ ℝ)-valued; reason: p. 15 defines every comparison involving γ lexicographically and Algorithm 2 represents a + γb by the pair (a, b) (p. 16); this is that model
--   - reading: the current price vector p (Section 4 fixes the price of the current iteration of Algorithm 1) → every price vector p ∈ R^M_+; reason: the results hold at a fixed but arbitrary price; Algorithm 2 takes any price as input and no property of the run is used
--   - reading: min over z' ∈ R^{X*}_+ → min over z' ∈ (ℝ ×ₗ ℝ)^{X*}, z' ≥ 0; reason: z*|_{X*} = χ_{X*} + γt (Theorem 4.3 (iii)) and the weights w_ij involve γ, so the variable must range over the same lexicographic values for z*|_{X*} to be a candidate
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Lemma 4.10, p. 19

import Mathlib
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Lemma 4.10** (Oki and Sato, arXiv:2604.10563v3, Lemma 4.10, p. 19). Let `p ∈ ℝ^M_+`, `X*`
the minimal maximally over-demanded set at `p` and `z*` the minimal solution of (D2). The
restriction `z*|_{X*}` is the unique minimal solution of
`min_{z' ≥ 0 on X*} ∑_i max_{y_i ∈ [0,s]^{X*}_ℤ} (ṽ_i(y_i) − ∑_{j ∈ X*} z'_j y_ij) + ∑_{j ∈ X*} s_j z'_j`,
with `ṽ_i(y) = ∑_{j ∈ X*} w_ij y_j` on `P(ρ̃_i)` and `−∞` elsewhere.

**Formalization Note.** Since `z*` and `w` involve the infinitesimal `γ`, `z'` ranges over
`(ℝ ×ₗ ℝ)^{X*}` with `z' ≥ 0`. "Unique minimal solution": a feasible minimizer `≤` every
minimizer. -/
theorem lemma_4_10 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (Xs : Finset M) (hXs : IsMinMaxOverDemanded mk p Xs)
    (zs : M → ℝ ×ₗ ℝ) (hzs : IsD2MinimalSol mk p zs) :
    (∀ j : Xs, 0 ≤ restrictVec zs Xs j) ∧
      (∀ z' : Xs → ℝ ×ₗ ℝ, (∀ j, 0 ≤ z' j) →
        virtObj mk p Xs (restrictVec zs Xs) ≤ virtObj mk p Xs z') ∧
      ∀ z'' : Xs → ℝ ×ₗ ℝ, (∀ j, 0 ≤ z'' j) →
        (∀ z' : Xs → ℝ ×ₗ ℝ, (∀ j, 0 ≤ z' j) → virtObj mk p Xs z'' ≤ virtObj mk p Xs z') →
        restrictVec zs Xs ≤ z'' := by sorry

end FrictionAuction
