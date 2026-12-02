-- Prove2me | Theorems.hex_6d.hex_6d.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Mhat
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_iii_Mhat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:45:40.092004+00:00
-- url     : https://prove2.me/theorems/6d6da9eb-33ae-5a80-b39e-c42cc0907544
-- title:
--   Lemma 4.4(iii): $\hat M^n\to0$ uniformly on compacts in probability
-- statement:
--   This is the last claim of Lemma 4.4(iii) of Atar and Ichiba: the martingale part of the routed load-balancing arrivals vanishes in the diffusion limit.
--
--   For the $n$-th system let $A^n_i(t)$ be the number of load-balancing jobs routed to queue $i$ by time $t$, $\hat A^n_i=n^{-1/2}A^n_i$, and
--   $$\hat P^n_i(t)=\hat\lambda^n_0\int_0^tp_{\mathcal R^n_i(s)}\,ds,\qquad \hat M^n_i(t)=\hat A^n_i(t)-\hat P^n_i(t),$$
--   where $\hat\lambda^n_0=n^{-1/2}\lambda^n_0$ and $\mathcal R^n_i(s)=\mathrm{rank}(i;X^n(s))$. Under the heavy-traffic scaling, $\hat M^n\to0$ uniformly on compact time intervals in probability: for every $t\ge0$ and $\varepsilon>0$,
--   $$\lim_{n\to\infty}P\Big(\sup_{s\in[0,t]}\|\hat M^n(s)\|\ge\varepsilon\Big)=0 .$$
--
--   In the paper this follows from Lemma 4.3, by which $\hat M^n_i$ is a martingale with $[\hat M^n_i](t)=n^{-1}A^n_i(t)$, together with $E[n^{-1}A^n_i(t)]\le n^{-1}(\lambda_0+1)n^{1/2}t$ and Doob's inequality. Consequently $\hat A^n_i$ inherits C-tightness from $\hat P^n_i$.
--
--   **Formalization Note** Uniform convergence on compacts in probability is `UocInProb`, with the $\ell^1$ norm on $\mathbb R^N$.
-- source:
--   Atar & Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load Balancing Model, arXiv:2409.15121v1, Section 4.1, Lemma 4.4(iii) and its proof (p. 13), using Lemma 4.3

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

theorem lemma_4_4_iii_Mhat {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) :
    UocInProb S.P (Mhat S) (fun _ _ => 0) := by sorry

end RankBasedSDI.LoadBalancing
