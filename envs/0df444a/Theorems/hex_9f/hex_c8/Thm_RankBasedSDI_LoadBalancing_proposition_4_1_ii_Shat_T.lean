-- Prove2me | Theorems.hex_9f.hex_c8.Thm_RankBasedSDI_LoadBalancing_proposition_4_1_ii_Shat_T
-- name    : RankBasedSDI.LoadBalancing.proposition_4_1_ii_Shat_T
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:47.381162+00:00
-- url     : https://prove2.me/theorems/9fc8bba0-7d7c-5f73-9b6c-c1542f266e35
-- title:
--   Prop 4.1(ii): $\hat S^n(T^n)-\hat S^n\to0$ u.o.c. in probability
-- statement:
--   **The busy-time change in the service process is asymptotically negligible.**
--
--   Assume heavy traffic and $(\mathrm{IC}_0)$. For the $n$-th system let $\hat S^n_i(t)=n^{-1/2}\big(S^n_i(t)-\mu^n_it\big)$ be the centred potential-service process of server $i$ (4.1), and let $T^n_i(t)$ be its cumulative busy time (2.2). Then
--
--   $$
--   \hat S^n_i\big(T^n_i(\cdot)\big)-\hat S^n_i(\cdot)\ \longrightarrow\ 0
--   $$
--
--   uniformly on compact time intervals in probability: for every $t\ge0$ and $\varepsilon>0$,
--
--   $$
--   P\Big(\sup_{0\le s\le t}\ \sum_i\big|\hat S^n_i(T^n_i(s))-\hat S^n_i(s)\big|\ge\varepsilon\Big)\to0 .
--   $$
--
--   This is the step "$T^n_i\to\iota$ in probability. This and the $C$-tightness of $\hat S^n_i$ implies that $\hat S^n_i(T^n_i)-\hat S^n_i\to0$ in probability" in the proof of Proposition 4.1(ii) of Atar–Ichiba. The convergence $T^n_i\to\iota$ follows from $\hat L^n_i=n^{-1/2}\mu^n_i(\iota-T^n_i)$, the tightness of $\hat L^n_i$ and $\mu^n_i\sim n\mu_i$.
--
--   **Formalization Note** Uniform convergence on compacts in probability is the mission's `UocInProb` with the $\ell^1$ norm over coordinates; `S.T n i ω t` is the busy time $T^n_i(t)$.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii), first paragraph ("T^n_i→ι in probability. This and the C-tightness of Ŝ^n_i implies that Ŝ^n_i(T^n_i)−Ŝ^n_i→0 in probability")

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

theorem proposition_4_1_ii_Shat_T {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    UocInProb S.P (fun n ω t i => Shat S n ω (S.T n i ω t) i - Shat S n ω t i)
      (fun _ _ => 0) := by sorry

end RankBasedSDI.LoadBalancing
