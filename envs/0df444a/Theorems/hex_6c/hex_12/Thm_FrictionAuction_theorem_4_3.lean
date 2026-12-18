-- Prove2me | Theorems.hex_6c.hex_12.Thm_FrictionAuction_theorem_4_3
-- name    : FrictionAuction.theorem_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:34:51.081206+00:00
-- url     : https://prove2.me/theorems/6c121ea1-0188-553d-9a9e-e4815bb9a5b6
-- title:
--   Theorem 4.3 — (D2): lattice of minimizers, strong duality with (P2), z* = χ_{X*} + γt
-- statement:
--   Let $p\in\mathbb R^M_+$. For the problem (D2): (i) the set of minimizers of (D2) forms a lattice (closed under componentwise $\vee$ and $\wedge$) and the unique minimal solution $z^*$ exists; (ii) the optimal value of (D2) coincides with that of (P2) (attained by a feasible solution of (P2)); (iii) $z^*=\chi_{X^*}+\gamma t$ for some $t\in\mathbb R^M$, where $X^*$ is the minimal maximally over-demanded set at $p$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: γ (or ε in Section 7.2) a sufficiently small positive constant with comparisons a₁ + γb₁ > a₂ + γb₂ iff a₁ > a₂ or (a₁ = a₂ and b₁ > b₂) → a + γb is toLex (a, b) in ℝ ×ₗ ℝ (lexicographic order, componentwise addition); dual variables are (ℝ ×ₗ ℝ)-valued; reason: p. 15 defines every comparison involving γ lexicographically and Algorithm 2 represents a + γb by the pair (a, b) (p. 16); this is that model
--   - reading: the current price vector p (Section 4 fixes the price of the current iteration of Algorithm 1) → every price vector p ∈ R^M_+; reason: the results hold at a fixed but arbitrary price; Algorithm 2 takes any price as input and no property of the run is used
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 4.3, p. 16

import Mathlib
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Theorem 4.3** (Oki and Sato, arXiv:2604.10563v3, Theorem 4.3, p. 16). For the problem (D2)
at a price vector `p ∈ ℝ^M_+`:
(i) the set of minimizers of (D2) forms a lattice and the unique minimal solution `z*` exists;
(ii) the optimal value of (D2) coincides with that of (P2);
(iii) `z* = χ_{X*} + γt` for some `t ∈ ℝ^M`, where `X*` is the minimal maximally over-demanded
set at `p`.

**Formalization Note.** `γ` is the lexicographic infinitesimal of p. 15, so `z ∈ (ℝ ×ₗ ℝ)^M`
and (iii) reads `z*_j = toLex (χ_{X*}(j), t_j)`. (i): minimizers are closed under the pointwise
`⊔` and `⊓`, and some minimizer lies below every minimizer. (ii): (P2) attains its maximum at a
feasible `x` with `∑ w_ij x_ij = L(z*)`. -/
theorem theorem_4_3 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (∀ z z' : M → ℝ ×ₗ ℝ, IsD2Minimizer mk p z → IsD2Minimizer mk p z' →
        IsD2Minimizer mk p (z ⊔ z') ∧ IsD2Minimizer mk p (z ⊓ z')) ∧
      ∃ zs : M → ℝ ×ₗ ℝ, IsD2MinimalSol mk p zs ∧
        (∃ x : N → M → ℤ, IsP2Feasible mk p x ∧
          (∀ x' : N → M → ℤ, IsP2Feasible mk p x' → p2Obj mk p x' ≤ p2Obj mk p x) ∧
          p2Obj mk p x = d2Obj mk p zs) ∧
        ∀ Xs : Finset M, IsMinMaxOverDemanded mk p Xs →
          ∃ t : M → ℝ, ∀ j, zs j = toLex ((if j ∈ Xs then (1 : ℝ) else 0), t j) := by sorry

end FrictionAuction
