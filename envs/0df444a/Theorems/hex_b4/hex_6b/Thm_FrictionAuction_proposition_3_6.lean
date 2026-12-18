-- Prove2me | Theorems.hex_b4.hex_6b.Thm_FrictionAuction_proposition_3_6
-- name    : FrictionAuction.proposition_3_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:01.888664+00:00
-- url     : https://prove2.me/theorems/b46bce02-a47f-5a07-97b4-c7b6c5e102ac
-- title:
--   Proposition 3.6 — monotonicity of rank and requirement functions
-- statement:
--   Let $p\le p'$ be price vectors in $\mathbb R^M_+$ and $Y\subseteq\{j\in M:p_j=p'_j\}$. For each buyer $i$:
--   (i) $\check\rho_i(Y;p)\le\check\rho_i(Y;p')$ and $\hat\rho_i(Y;p)\le\hat\rho_i(Y;p')$;
--   (ii) $\mu_i(Y;p)\le\mu_i(Y;p')$ and $\mu_i(M\setminus Y;p)\ge\mu_i(M\setminus Y;p')$. Furthermore, if $\mu_i(M\setminus Y;p)=\mu_i(M\setminus Y;p')$, then $\check\rho_i(M;p)=\check\rho_i(M;p')$ and $\check\rho_i(Y;p)=\check\rho_i(Y;p')$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Proposition 3.6, p. 10

import Mathlib
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

namespace FrictionAuction

/-- **Proposition 3.6** (Oki and Sato, arXiv:2604.10563v3, Proposition 3.6, p. 10). Let
`p ≤ p'` be price vectors in `ℝ^M_+` and `Y ⊆ {j ∈ M : p_j = p'_j}`. Then for each buyer `i`:
(i) `ρ̌_i(Y; p) ≤ ρ̌_i(Y; p')` and `ρ̂_i(Y; p) ≤ ρ̂_i(Y; p')`;
(ii) `µ_i(Y; p) ≤ µ_i(Y; p')` and `µ_i(M ∖ Y; p) ≥ µ_i(M ∖ Y; p')`. Furthermore, if
`µ_i(M ∖ Y; p) = µ_i(M ∖ Y; p')`, then `ρ̌_i(M; p) = ρ̌_i(M; p')` and `ρ̌_i(Y; p) = ρ̌_i(Y; p')`. -/
theorem proposition_3_6 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p p' : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hpp' : p ≤ p') (Y : Finset M)
    (hY : ∀ j ∈ Y, p j = p' j) (i : N) :
    (rankMin mk i Y p ≤ rankMin mk i Y p' ∧ rankMax mk i Y p ≤ rankMax mk i Y p') ∧
    (req mk i Y p ≤ req mk i Y p' ∧
      req mk i (Finset.univ \ Y) p' ≤ req mk i (Finset.univ \ Y) p) ∧
    (req mk i (Finset.univ \ Y) p = req mk i (Finset.univ \ Y) p' →
      rankMin mk i Finset.univ p = rankMin mk i Finset.univ p' ∧
        rankMin mk i Y p = rankMin mk i Y p') := by sorry

end FrictionAuction
