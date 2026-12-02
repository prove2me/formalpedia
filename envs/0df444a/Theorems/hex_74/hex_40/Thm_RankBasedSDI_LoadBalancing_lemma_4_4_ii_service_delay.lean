-- Prove2me | Theorems.hex_74.hex_40.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_service_delay
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_ii_service_delay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:52:25.795229+00:00
-- url     : https://prove2.me/theorems/744027b8-c1c5-5e5f-9a7d-ef307739cd22
-- title:
--   Lemma 4.4(ii): the initial residual service time is negligible
-- statement:
--   This is the delay step in the proof of Lemma 4.4(ii) of Atar–Ichiba. The initial residual service time $Z^n_i(0)$ is negligible on the diffusion scale, so the scaled potential service process $\hat S^n_i$ is asymptotically the scaled *undelayed* renewal process.
--
--   Fix a server $i\in[N]$. Let $S^n_i(t)=\max\{k\ge0:\sum_{j=0}^{k-1}Z^n_i(j)\le t\}$ be the potential service process (2.8), and let $\hat S^n_i(t)=n^{-1/2}(S^n_i(t)-\mu^n_it)$ as in (4.1). Let
--
--   $$
--   R^n_i(t)=\max\Big\{k\ge0:\ \sum_{j=1}^{k}Z^n_i(j)\le t\Big\},\qquad \hat R^n_i(t)=n^{-1/2}\big(R^n_i(t)-\mu^n_it\big),
--   $$
--
--   be the renewal process of the i.i.d. service times $Z^n_i(1),Z^n_i(2),\dots$, i.e. the same process without the initial residual time. Assume (2.11) and (2.13), $n^{1/2}Z^n_i(0)\to0$ in probability. Then:
--
--   1. For every fixed $t\ge0$,
--   $$
--   \hat S^n_i(t)-\hat R^n_i(t)\ \longrightarrow\ 0\quad\text{in probability}.
--   $$
--   2. **Modulus bound.** For every $T\in\mathbb N$ and $\varepsilon,\eta>0$ there is $\delta>0$ such that, for all large $n$,
--   $$
--   \mathbb P\Big(\exists\, s,t\in[0,T],\ |s-t|\le\delta,\ |\hat S^n_i(s)-\hat S^n_i(t)|\ge\varepsilon\Big)\le\eta .
--   $$
--
--   In the paper this is the remark that, in the expansion of the inverse of $Z^n_i(0)+\sum_{j\ge1}Z^n_i(j)$, *"the first term converges to $0$ in probability by (2.13)"*. Together with the FCLT for $\hat R^n_i$ it yields the convergence of $\hat S^n_i$ in Lemma 4.4(ii).
--
--   **Formalization Note.** $\hat S^n_i$ is the model's `Shat`, built from the process `S.S`, which equals the potential service count almost surely. $R^n_i(t)$ is `renewalCount` of the partial sums $\sum_{l<k}Z^n_i(l+1)$, read via `toNat`. The probability in the modulus bound is the outer measure of the event.
-- source:
--   Atar–Ichiba 2024, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load-Balancing Model, https://arxiv.org/abs/2409.15121v1, proof of Lemma 4.4(ii) (first term n^{1/2}(Z^n_i(0) − (μ^n_i)^{-1}) of the expansion of S^n_i; negligible by (2.13), with (2.8), (2.11), (4.1))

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
open BellWilliams2001.ThresholdPolicy Set

namespace RankBasedSDI.LoadBalancing

theorem lemma_4_4_ii_service_delay {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N) :
    let R (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
      (((renewalCount (fun k => ∑ l ∈ Finset.range k, S.Z n i (l + 1) ω) t).toNat : ℝ) -
        S.mu n i * t) / Real.sqrt n
    (∀ t : ℝ, 0 ≤ t → TendstoInMeasure S.P (fun (n : ℕ) ω => Shat S n ω t i - R n ω t) atTop
      (fun _ => 0)) ∧
    (∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Shat S n ω s i - Shat S n ω t i|} ≤ ENNReal.ofReal η) := by sorry

end RankBasedSDI.LoadBalancing
