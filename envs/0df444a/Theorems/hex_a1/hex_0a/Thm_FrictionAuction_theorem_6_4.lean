-- Prove2me | Theorems.hex_a1.hex_0a.Thm_FrictionAuction_theorem_6_4
-- name    : FrictionAuction.theorem_6_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:32:14.638721+00:00
-- url     : https://prove2.me/theorems/a10a3a29-a79a-5841-b801-0d319bff39f3
-- title:
--   Theorem 6.4 — the scaled Lyapunov function solves Problem 6.2 in the separable case (corrected: convex hull in (16), subdifferential over ℝ^M)
-- statement:
--   Under Assumption 4.1, the scaled Lyapunov function $\tilde L(p)=\sum_i\max_{x\in[0,s]_{\mathbb Z}}\big(v_i(x)/\alpha_i-\sum_j\beta_jp_jx_j\big)+\sum_j\beta_jp_js_j$ of (17) satisfies all the requirements of Problem 6.2, for $\bar p$ the minimum equilibrium price vector, with the direction map $(d(p))_j:=1/\beta_j$: $\tilde L$ is polyhedral convex and nonnegative on $\mathbb R^M_+$, $d(p)\in\mathbb R^M_{++}$, and for every $p\in\mathbb R^M_+$ with $p\le\bar p$, $\partial\tilde L(p)=\beta\circ(s-\operatorname{conv}\sum_iD_i(p))$ and $0\in\partial\tilde L(p)\iff\tilde L'(p;X)\ge0$ for all $X\subseteq M$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - correction: (16): ∂L(p) = d_p^{-1} ∘ (s − ∑_i D_i(p)) with ∑_i D_i(p) the Minkowski sum of the (finite) demand sets → ∂L̃(p) = β ∘ (s − conv ∑_i D_i(p)); reason: a subdifferential is convex while ∑_i D_i(p) is finite, so the printed (16) fails whenever demand is not unique; the proof (p. 24) computes ∂Ṽ_i(p) = conv{−x∘β : x ∈ D_i(p)} by Danskin's theorem, i.e. the convex hull
--   - correction: L̃ : R^M_+ → R_+ and its subdifferential → L̃ given by formula (17) on all of ℝ^M, with ∂L̃(p) taken in ℝ^M; reason: for the function restricted to R^M_+, ∂L̃(0) also contains −e_j for every j, so (16) fails at p = 0 ≤ p̄; the proof applies Danskin's theorem to the formula, which is the ℝ^M subdifferential. Excluded cases: none for L̃, whose formula is defined on ℝ^M
--   - encoding: p̄ the minimum equilibrium price → every pbar with IsMinEquilibriumPrice mk pbar; reason: same object; its existence is not presupposed
--   - encoding: L'(p; X) = lim_{ε→+0} (L(p + ε(d_p ∘ χ_X)) − L(p))/ε → Filter.limUnder along 𝓝[>] 0 of the difference quotient; reason: for a polyhedral convex L the one-sided limit exists, so limUnder is the limit
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 6.4, p. 23

import Mathlib
import Definitions.hex_b4.hex_8c.Def_FrictionAuction_Lyapunov

namespace FrictionAuction

/-- **Theorem 6.4** (Oki and Sato, arXiv:2604.10563v3, Theorem 6.4, p. 23). Under Assumption 4.1,
the scaled Lyapunov function `L̃` defined in (17) satisfies all the requirements in Problem 6.2 with
the direction map `d` given by `(d(p))_j := 1/β_j` for each `j ∈ M`.

**Formalization Note.** Problem 6.2 refers to the minimum equilibrium price `p̄`; the statement
holds for every `p̄` that is the minimum equilibrium price vector. `L̃` is the formula (17) on all
of `ℝ^M`; the requirements are those of `SolvesProblem62`. -/
theorem theorem_6_4 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (α : N → ℝ) (β : M → ℝ) (hA : Assumption41 mk α β)
    (pbar : M → ℝ) (hpbar : IsMinEquilibriumPrice mk pbar) :
    SolvesProblem62 mk pbar (scaledLyapunov mk α β) (fun _ j => 1 / β j) := by sorry

end FrictionAuction
