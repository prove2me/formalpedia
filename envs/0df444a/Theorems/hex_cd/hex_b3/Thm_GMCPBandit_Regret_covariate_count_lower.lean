-- Prove2me | Theorems.hex_cd.hex_b3.Thm_GMCPBandit_Regret_covariate_count_lower
-- name    : GMCPBandit.Regret.covariate_count_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:11:13.126512+00:00
-- url     : https://prove2.me/theorems/cdb3976c-1980-5f20-8801-3c5a1bea204f
-- title:
--   Linear growth of the number of covariates in $U_k$: $\mathbb P(\#\{s\le T:X_s\in U\}\le pT/2)\le e^{-pT/10}$
-- statement:
--   Consider the random primitives of the G-MCP-Bandit: covariates $X_s\sim\mathcal P_x$, i.i.d. over rounds $s\ge1$. Let $U$ be a measurable set of covariates with $\mathcal P_x(U)\ge p$ (for instance $U=U_k$ and $p=p^*$ for $k\in\mathcal K_o$, by A.3). Then for every horizon $T$,
--   $$
--   \mathbb P\Big(\#\{1\le s\le T:X_s\in U\}\le\frac{pT}2\Big)\le e^{-pT/10}.
--   $$
--
--   This is the counterpart of Proposition 5 for the stream of all covariates. Proposition 5 states that the number of i.i.d. samples of $U_k$ in the whole sample is of order $T$ rather than $O(\log T)$, with failure probability $\exp(-(p^*)^2T/128)$. Here the count covers every round, regardless of the decision played, and the Chernoff bound gives the better exponent $pT/10$. Combined with the bound on the number of bad rounds (exploration rounds and rounds with inaccurate random-sample estimates), it shows that the whole sample $\mathcal W_k(t)$ of an optimal decision contains a positive fraction of all rounds.
--
--   **Formalization Note** The bound is the lower-tail Chernoff bound `indep_unit_sum_tails` for the independent indicators $\mathbf 1\{X_s\in U\}$, whose means are $\mathcal P_x(U)\ge p$. When $p\le0$ the event can still occur, and the bound $e^{-pT/10}\ge1$ is trivial.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 15, Proposition 5; pp. ec4–ec5, proof of Proposition 5 ((EC.24)–(EC.29)); A.3 (p. 8)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

open Classical in
/-- **The number of covariates falling in a set of probability `≥ p` grows linearly** (Proposition 5, for the
stream of all covariates). If `𝒫_x(U) ≥ p`, then the number of rounds `s ≤ T` with `X_s ∈ U` is at most
`pT/2` with probability at most `e^{−pT/10}`. -/
theorem covariate_count_lower {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A) (U : Set (Fin d → ℝ))
    (hU : MeasurableSet U) (p : ℝ) (hp : ENNReal.ofReal p ≤ PX U) (T : ℕ) :
    P.real {ω | (((Finset.Icc 1 T).filter (fun s => X s ω ∈ U)).card : ℝ) ≤ p * T / 2} ≤
      Real.exp (-(p * T / 10)) := by sorry

end GMCPBandit.Regret
