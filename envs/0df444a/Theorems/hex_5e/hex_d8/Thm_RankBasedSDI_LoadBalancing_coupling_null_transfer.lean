-- Prove2me | Theorems.hex_5e.hex_d8.Thm_RankBasedSDI_LoadBalancing_coupling_null_transfer
-- name    : RankBasedSDI.LoadBalancing.coupling_null_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:12:21.95652+00:00
-- url     : https://prove2.me/theorems/5ed8d0c6-7c2d-5063-8dda-8bb3f4b34077
-- title:
--   Closed path properties pass to coupling limits
-- statement:
--   **Closed path properties pass to coupling limits.**
--
--   Let $Z^n$, $n\in\mathbb N$, be $\mathbb R^m$-valued processes on a probability space $(\Omega,\mathcal F,P)$, and let $Z$ be a process on $(\Omega',\mathcal F',P')$ with $Z^n\Rightarrow Z$ in the coupling sense: on some probability space there are $Y^n\overset{d}{=}Z^n$ (for large $n$) and $Y\overset{d}{=}Z$ with càdlàg $Y^n$ and
--
--   $$
--   \sup_{0\le s\le t}\|Y^n(s)-Y(s)\|_1\to0 \quad\text{a.s., for every } t\ge0 .
--   $$
--
--   Let $\Phi$ be a real functional of paths $[0,\infty)\to\mathbb R^m$ such that
--
--   1. $\Phi$ is measurable for the product σ-algebra;
--   2. the zero set of $\Phi$ is closed under locally uniform limits in the following sense: whenever $f_k\to g$ uniformly on every $[0,t]$ and $\Phi(f_k)\to0$, then $\Phi(g)=0$;
--   3. $\Phi(Z^n)\to0$ in probability.
--
--   Then $\Phi(Z)=0$ almost surely.
--
--   This is the device by which identities and inequalities that hold for the prelimit processes up to errors vanishing in probability pass to their limit, as in "the map $\Gamma$ is continuous … hence $(X_i,L_i)=\Gamma(U_i)$" in the proof of Proposition 4.1(ii) of Atar–Ichiba.
--
--   **Formalization Note** Paths are compared on the time set `ℝ≥0` through `IdentDistrib`; coupling convergence is the mission's `CouplingConverges`.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii) (continuous-mapping step "The map Γ is continuous ... Hence (X_i,L_i)=Γ(U_i)"); Billingsley, Convergence of Probability Measures, 2nd ed., Thm 2.7 (continuous mapping)

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace RankBasedSDI.LoadBalancing

theorem coupling_null_transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P'] {m : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (Zlim : Ω' → ℝ → Fin m → ℝ) (h : CouplingConverges P P' Z Zlim)
    (Φ : (ℝ≥0 → Fin m → ℝ) → ℝ) (hΦm : Measurable Φ)
    (hΦclosed : ∀ (f : ℕ → ℝ → Fin m → ℝ) (g : ℝ → Fin m → ℝ),
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => supDist (f k) g t) atTop (𝓝 0)) →
      Tendsto (fun k => Φ (fun t => f k t)) atTop (𝓝 0) → Φ (fun t => g t) = 0)
    (hZ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {ω | ε ≤ |Φ (fun t => Z n ω t)|}) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P', Φ (fun t => Zlim ω t) = 0 := by sorry

end RankBasedSDI.LoadBalancing
