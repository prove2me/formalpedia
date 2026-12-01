-- Prove2me | Theorems.hex_c5.hex_7e.Thm_RankBasedSDI_LoadBalancing_eq_5_15_collision_null
-- name    : RankBasedSDI.LoadBalancing.eq_5_15_collision_null
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:30.1644+00:00
-- url     : https://prove2.me/theorems/c57ec932-99c5-5623-80e8-6f0af8c5f93d
-- title:
--   (5.15): coordinates of an (SDIR) solution meet on a Lebesgue-null set of times
-- statement:
--   This is the displayed estimate (5.15) of Atar and Ichiba, in the proof of Theorem 2.3: for a weak solution of the reflected rank-based stochastic differential inclusion, two distinct coordinates spend zero Lebesgue time together.
--
--   Let $b,m\in\mathbb R^N$ and $\sigma\in(0,\infty)^N$. Let $(X,L,B)$, with drift process $\beta$, be a weak solution of (SDIR) on a filtered probability space $(\Omega,\mathcal F,\mathbb F,P)$: $B$ is an $N$-dimensional $\mathbb F$-Brownian motion, $X$ has continuous paths in $\mathbb R^N_+$, each $L_i$ is continuous, nondecreasing with $L_i(0)=0$, and almost surely, for all $t\ge0$ and $i\in[N]$,
--   $$X_i(t)=X_i(0)+\sigma_iB_i(t)+m_it+\int_0^t\beta_i(s)\,ds+L_i(t),\qquad \int_0^\infty X_i\,dL_i=0,$$
--   with $\beta(t)\in\mathrm{conv}\{b_\pi:\pi\in\mathfrak P(X(t))\}$ for a.e. $t\ge0$. Then, almost surely, for every pair $i\neq j$ and every $t\ge0$,
--   $$\int_0^t \mathbf 1_{\{X_i(u)=X_j(u)\}}\,du=\operatorname{Leb}\{u\in[0,t]: X_i(u)=X_j(u)\}=0 .$$
--
--   In the paper this is the step that turns a solution of the inclusion (SDIR) into a solution of the equation (SDER): off a Lebesgue-null set of times all coordinates are distinct, so the drift set is the single vector $b_{\mathrm{rank}(\cdot;X(t))}$. It is also the fact needed to identify the regulators $L$ of two solutions with the same $X$.
--
--   **Formalization Note** The statement takes the same hypotheses as the milestone `RankBasedSDI.LoadBalancing.eq_5_15` and is its first conjunct. The paper's argument applies Tanaka's formula and Itô's formula to $\phi(\varepsilon^{-1}|X_i-X_j|)$, using that the martingale part of $X_i-X_j$ has quadratic variation $(\sigma_i^2+\sigma_j^2)t$.
-- source:
--   Atar & Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load Balancing Model, arXiv:2409.15121v1, Section 5, proof of Theorem 2.3, display (5.15) (p. 17)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem eq_5_15_collision_null {N : ℕ} (b m σ : Fin N → ℝ) (hσ : ∀ i, 0 < σ i)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X L B β : Ω → ℝ → Fin N → ℝ) (h : IsWeakSolutionSDIR b m σ P F X L B β) :
    ∀ᵐ ω ∂P, ∀ i j : Fin N, i ≠ j → ∀ t : ℝ, 0 ≤ t →
      volume {u : ℝ | u ∈ Set.Icc 0 t ∧ X ω u i = X ω u j} = 0 := by sorry

end RankBasedSDI.LoadBalancing
