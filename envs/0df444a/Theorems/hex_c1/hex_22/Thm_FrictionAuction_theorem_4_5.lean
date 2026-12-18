-- Prove2me | Theorems.hex_c1.hex_22.Thm_FrictionAuction_theorem_4_5
-- name    : FrictionAuction.theorem_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:35:24.648655+00:00
-- url     : https://prove2.me/theorems/c1228b78-8b31-55bb-ba5c-17ceb54ae62c
-- title:
--   Theorem 4.5 — local decrease of L at z* along −γξχ_X
-- statement:
--   Let $p\in\mathbb R^M_+$, $X^*$ the minimal maximally over-demanded set at $p$, $z^*$ the minimal solution of (D2), and $d^*$ the direction returned by Algorithm 2. There is $\delta>0$ such that for every $\varepsilon\in(0,\delta)$: for any nonempty $X\subseteq X^*$ there exists $\tau>0$ such that for all $\xi\in(0,\tau)$, $L(z^*-\gamma\xi\chi_X)\le L(z^*)-\gamma\xi\,(s(X)-\check\rho(X;p+\varepsilon d^*))$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: γ (or ε in Section 7.2) a sufficiently small positive constant with comparisons a₁ + γb₁ > a₂ + γb₂ iff a₁ > a₂ or (a₁ = a₂ and b₁ > b₂) → a + γb is toLex (a, b) in ℝ ×ₗ ℝ (lexicographic order, componentwise addition); dual variables are (ℝ ×ₗ ℝ)-valued; reason: p. 15 defines every comparison involving γ lexicographically and Algorithm 2 represents a + γb by the pair (a, b) (p. 16); this is that model
--   - reading: the current price vector p (Section 4 fixes the price of the current iteration of Algorithm 1) → every price vector p ∈ R^M_+; reason: the results hold at a fixed but arbitrary price; Algorithm 2 takes any price as input and no property of the run is used
--   - reading: for any ε ∈ (0, δ), with δ fixed implicitly so that Lemma 3.7 holds (p. 11) → ∃ δ > 0, ∀ ε ∈ (0, δ); reason: the paper fixes δ once and for all; its choice in the proof of Lemma 3.7 (eq. (26), p. 35) also keeps every slope of q_ij constant along the segment, which the conclusion needs
--   - encoding: X* and d* returned by Algorithm 2 → X* the minimal maximally over-demanded set, and (X₀, d*) any output of Algorithm 2 at p; reason: Theorem 4.3 (iii) makes Algorithm 2's set equal to X*; the statement uses the paper's X* for the range of X
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 4.5, p. 17

import Mathlib
import Definitions.hex_f0.hex_fa.Def_FrictionAuction_DualD2

namespace FrictionAuction

/-- **Theorem 4.5** (Oki and Sato, arXiv:2604.10563v3, Theorem 4.5, p. 17). Let `p ∈ ℝ^M_+`, `X*`
the minimal maximally over-demanded set at `p`, `z*` the minimal solution of (D2) and `d*` the
direction returned by Algorithm 2. For any nonempty `X ⊆ X*` there is `τ > 0` such that for all
`ξ ∈ (0, τ)`: `L(z* − γξχ_X) ≤ L(z*) − γξ (s(X) − ρ̌(X; p + εd*))`.

**Formalization Note.** `ε` is the one fixed after Lemma 3.7 for `d*` (p. 11): the statement is
`∃ δ > 0, ∀ ε ∈ (0, δ)`, then `∀ X, ∃ τ`. `γ` is the lexicographic infinitesimal (p. 15):
`γξχ_X` has entries `toLex (0, ξ)` on `X` and `0` elsewhere, and
`γξ(s(X) − ρ̌(X; p + εd*)) = toLex (0, ξ (s(X) − ρ̌(X; p + εd*)))`. -/
theorem theorem_4_5 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (Xs : Finset M) (hXs : IsMinMaxOverDemanded mk p Xs)
    (zs : M → ℝ ×ₗ ℝ) (hzs : IsD2MinimalSol mk p zs) (X₀ : Finset M) (ds : M → ℝ)
    (hds : IsAlg2Output mk p X₀ ds) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ X ⊆ Xs, X.Nonempty → ∃ τ : ℝ, 0 < τ ∧ ∀ ξ : ℝ, 0 < ξ → ξ < τ →
        d2Obj mk p (fun j => zs j - if j ∈ X then toLex ((0 : ℝ), ξ) else 0) ≤
          d2Obj mk p zs -
            toLex ((0 : ℝ), ξ * ((setSum mk.s X : ℝ) - (rankMinTot mk X (p + ε • ds) : ℝ))) := by sorry

end FrictionAuction
