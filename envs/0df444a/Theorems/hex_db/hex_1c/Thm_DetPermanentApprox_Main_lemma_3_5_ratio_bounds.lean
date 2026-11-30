-- Prove2me | Theorems.hex_db.hex_1c.Thm_DetPermanentApprox_Main_lemma_3_5_ratio_bounds
-- name    : DetPermanentApprox.Main.lemma_3_5_ratio_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:36:11.298878+00:00
-- url     : https://prove2.me/theorems/db1c2f16-f26f-4280-ad31-d63e686bb990
-- title:
--   Lemma 3.5 (ratio form): zero-freeness and bounds for $R_{H,v}$ and $D_\sigma R_{H,v}$
-- statement:
--   This is the part of Lemma 3.5 that concerns the ratios $R_{H,v}$, stated directly in terms of partition functions of induced subgraphs.
--
--   Let $G=(V,E)$ be a finite simple graph with $|V|\ge 2$, let $K\ge 1$ be rational, and let $y\in D_K$, i.e. $\sum_{e\ni v}e^{y_e}\le K$ for every vertex $v$; write $w=e^y$. Put $\rho=1/(4K)$, $\tau(z)=\rho z/(1-z)$, $z_\star=4K/(4K+1)$ and $R=(1+z_\star)/2$. For $S\subseteq V$ let $Z_S(w)=\sum_M\prod_{e\in M}w_e$ be the matching partition function of the induced subgraph $G[S]$, and for $v\in S$ let
--
--   $$R_{S,v}(sw)=\frac{Z_{S\setminus\{v\}}(sw)}{Z_S(sw)} .$$
--
--   Then:
--
--   1. $Z_S(\tau(z)w)\ne 0$ for every $S\subseteq V$ and every complex $|z|<1$;
--   2. $|R_{S,v}(\tau(z)w)|\le 2$ for every $S$, every $v\in S$ and $|z|\le R$;
--   3. for every sign vector $\sigma\in\{-1,1\}^E$, with $D_\sigma=\sum_f\sigma_f\,\partial/\partial y_f$ the signed derivative in the logarithmic weights,
--   $$|D_\sigma R_{S,v}(\tau(z)e^{y})|\le 36K\qquad(|z|\le R).$$
--
--   These are the statements proved in the course of Lemma 3.5 (the inverse bound $\|(I+\tau(z)B^2)^{-1}\|_2\le 2$, the induction giving nonvanishing, the bound $|R_{H,v}|\le 2$, and the bound $|D_\sigma R_{H,v}|\le 36K$ obtained from $B_\sigma=P_\sigma+P_\sigma^T$). They feed the derivative bounds (3.8) and (3.9) for $\partial_e F_y=\tau w_eR_{G,u}R_{G-u,v}$ and its signed derivatives.
--
--   **Formalization Note** The derivative is the Fréchet derivative in $y\in\mathbb R^E$ of the complex-valued function $y'\mapsto R_{S,v}(\tau(z)e^{y'})$ at the given point $y$, evaluated on the coordinate vector of $f$.
-- source:
--   Vishesh Jain, Dingding Dong, STOC 2027 submission #704 (October 2026), Lemma 3.5 and its proof, pp. 16-18 (inverse bound, nonvanishing induction, |R| <= 2, |D_sigma R| <= 36K); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/704.pdf

import Mathlib
import Definitions.hex_97.hex_e7.Def_DetPermanentApprox_Main_Analysis

namespace DetPermanentApprox.Main
theorem lemma_3_5_ratio_bounds {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (hG : IsSimple G) (hN : 2 ≤ Fintype.card V)
    (K : ℚ) (hK : 1 ≤ K) (y : E → ℝ) (hy : y ∈ degreeRegion G (K : ℝ)) :
    (∀ (S : Finset V) (z : ℂ), ‖z‖ < 1 →
      complexZ G S (fun e => tau K z * (Real.exp (y e) : ℂ)) ≠ 0) ∧
    (∀ (S : Finset V) (v : V), v ∈ S → ∀ z : ℂ, ‖z‖ ≤ radius K →
      ‖complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y e) : ℂ)) /
        complexZ G S (fun e => tau K z * (Real.exp (y e) : ℂ))‖ ≤ 2) ∧
    (∀ (S : Finset V) (v : V), v ∈ S → ∀ (σ : E → ℝ), (∀ f, σ f = -1 ∨ σ f = 1) →
      ∀ z : ℂ, ‖z‖ ≤ radius K →
      ‖∑ f, (σ f : ℂ) * partialC (fun y' : E → ℝ =>
          complexZ G (S.erase v) (fun e => tau K z * (Real.exp (y' e) : ℂ)) /
            complexZ G S (fun e => tau K z * (Real.exp (y' e) : ℂ))) y f‖ ≤ 36 * (K : ℝ)) := by sorry
end DetPermanentApprox.Main
