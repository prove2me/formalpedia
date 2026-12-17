-- Prove2me | Theorems.hex_be.hex_ca.Thm_FrictionAuction_theorem_6_3
-- name    : FrictionAuction.theorem_6_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:29.081216+00:00
-- url     : https://prove2.me/theorems/becac40e-bb72-5b86-ab67-84278ac6dc6f
-- title:
--   Theorem 6.3 — a solution of Problem 6.2 characterizes equilibrium prices below p̄ (corrected: convex hull in (16), subdifferential over ℝ^M)
-- statement:
--   Suppose that a polyhedral convex function $L$ and a direction map $d$ satisfying the conditions of Problem 6.2 exist, for $\bar p$ the minimum equilibrium price vector. Then for any $p\in\mathbb R^M_+$ with $p\le\bar p$ the following are equivalent: (i) $p$ is an equilibrium price vector, (ii) $0\in\partial L(p)$, and (iii) $L'(p;X)\ge0$ for all $X\subseteq M$, where $L'(p;X)$ is the one-sided derivative of $L$ along $d_p\circ\chi_X$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - correction: (16): ∂L(p) = d_p^{-1} ∘ (s − ∑_i D_i(p)) with ∑_i D_i(p) the Minkowski sum of the (finite) demand sets → ∂L(p) = d_p^{-1} ∘ (s − conv ∑_i D_i(p)); reason: a subdifferential is convex while ∑_i D_i(p) is a finite set of integer vectors, so the printed equation fails whenever ∑_i D_i(p) has two points; the proof of Theorem 6.4 identifies D_i(p) with conv D_i(p) (p. 24: ∂Ṽ_i(p) = conv{−x∘β : x ∈ D_i(p)} = −β ∘ D_i(p)), which fixes the intended reading
--   - correction: L : R^M_+ → R_+ polyhedral convex, ∂L(p) its subdifferential → L : ℝ^M → ℝ, a maximum of finitely many affine functions, nonnegative on R^M_+, with ∂L(p) taken in ℝ^M; reason: the subdifferential of a function restricted to R^M_+ contains the normal cone of R^M_+ at prices with p_j = 0, and then (16) fails at p = 0 for the paper's own example (17); the proof of Theorem 6.4 differentiates the formula (17), which lives on ℝ^M. Excluded cases: none, since every finite polyhedral convex function on R^M_+ is the restriction of a maximum of finitely many affine functions on ℝ^M (DISPROOF.md)
--   - encoding: p̄ the minimum equilibrium price → a parameter pbar with IsMinEquilibriumPrice mk pbar; reason: same object; its existence is not presupposed
--   - encoding: L'(p; X) = lim_{ε→+0} (L(p + ε(d_p ∘ χ_X)) − L(p))/ε → Filter.limUnder along 𝓝[>] 0 of the difference quotient; reason: for a polyhedral convex L the one-sided limit exists, so limUnder is the limit
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 6.3, p. 23

import Mathlib
import Definitions.hex_b4.hex_8c.Def_FrictionAuction_Lyapunov

namespace FrictionAuction

/-- **Theorem 6.3** (Oki and Sato, arXiv:2604.10563v3, Theorem 6.3, p. 23). Suppose that a
polyhedral convex function `L` and a direction map `d` satisfying the conditions of Problem 6.2
exist (for `p̄` the minimum equilibrium price vector). Then for any `p ∈ ℝ^M_+` with `p ≤ p̄` the
following are equivalent: (i) `p` is an equilibrium price vector, (ii) `0 ∈ ∂L(p)`, and
(iii) `L'(p; X) ≥ 0` for all `X ⊆ M`.

**Formalization Note.** `p̄` is a parameter assumed to be the minimum equilibrium price vector.
Problem 6.2 is read as in `SolvesProblem62` (subdifferential in `ℝ^M`, convex hull of the
Minkowski sum in (16)); `L'(p; X)` is the derivative along `d_p ∘ χ_X`. -/
theorem theorem_6_3 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (pbar : M → ℝ) (hpbar : IsMinEquilibriumPrice mk pbar) (L : (M → ℝ) → ℝ)
    (d : (M → ℝ) → M → ℝ) (hL : SolvesProblem62 mk pbar L d)
    (p : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hle : p ≤ pbar) :
    (IsEquilibriumPrice mk p ↔ 0 ∈ subdiff L p) ∧
      (0 ∈ subdiff L p ↔ ∀ X : Finset M, 0 ≤ dirDeriv L p (fun j => d p j * chiR X j)) := by sorry

end FrictionAuction
