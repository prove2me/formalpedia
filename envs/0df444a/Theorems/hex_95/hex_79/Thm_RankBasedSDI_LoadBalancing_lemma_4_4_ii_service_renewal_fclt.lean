-- Prove2me | Theorems.hex_95.hex_79.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_service_renewal_fclt
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_ii_service_renewal_fclt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:45:00.845681+00:00
-- url     : https://prove2.me/theorems/957939d8-139d-5772-87ea-eed00a539d3f
-- title:
--   Lemma 4.4(ii): FCLT for the undelayed service renewal processes
-- statement:
--   This is the service-stream half of Lemma 4.4(ii) of Atar–Ichiba, for one server and the *undelayed* renewal process built from the i.i.d. service times. It is stated as a functional central limit theorem: the finite-dimensional distributions converge, and the paths satisfy an asymptotic modulus bound.
--
--   Fix a server $i\in[N]$. In the $n$-th system the service times $Z^n_i(1),Z^n_i(2),\dots$ are i.i.d. with law $\Phi^{\mathrm{ser},n}_i$, the image of $\Phi^{\mathrm{ser}}_i$ under $x\mapsto x/\mu^n_i$. The law $\Phi^{\mathrm{ser}}_i$ has mean $1$ and variance $(\sigma^{\mathrm{ser}}_i)^2\in(0,\infty)$. Let
--
--   $$
--   R^n_i(t)=\max\Big\{k\ge0:\ \sum_{j=1}^{k}Z^n_i(j)\le t\Big\}
--   $$
--
--   be the associated renewal counting process. It is the potential service process with the initial residual time $Z^n_i(0)$ removed. Put
--
--   $$
--   \hat R^n_i(t)=n^{-1/2}\big(R^n_i(t)-\mu^n_i t\big).
--   $$
--
--   Assume the scaling condition (2.11), $n^{-1/2}(\mu^n_i-n\mu_i)\to\hat\mu_i$ with $\mu_i>0$. Let $B$ be a standard one-dimensional Brownian motion with continuous paths, on any probability space. Then:
--
--   1. **Finite-dimensional convergence.** For all times $0\le\tau_1,\dots,\tau_q$,
--   $$
--   \big(\hat R^n_i(\tau_1),\dots,\hat R^n_i(\tau_q)\big)\ \Longrightarrow\ \big(\mu_i^{1/2}\sigma^{\mathrm{ser}}_iB(\tau_1),\dots,\mu_i^{1/2}\sigma^{\mathrm{ser}}_iB(\tau_q)\big).
--   $$
--   2. **Modulus bound.** For every $T\in\mathbb N$ and $\varepsilon,\eta>0$ there is $\delta>0$ such that, for all large $n$,
--   $$
--   \mathbb P\Big(\exists\, s,t\in[0,T],\ |s-t|\le\delta,\ |\hat R^n_i(s)-\hat R^n_i(t)|\ge\varepsilon\Big)\le\eta .
--   $$
--
--   In the proof of Lemma 4.4(ii) this is the step *"the summands are IID, and thus its limit in law is a zero drift Brownian motion with diffusion $\sigma^{\mathrm{ser}}_i$; hence by [Billingsley, §17] …"*. It is the renewal-process FCLT for the i.i.d. part of the service stream. The initial residual time $Z^n_i(0)$ is handled separately, using (2.13).
--
--   **Formalization Note.** $R^n_i(t)$ is `renewalCount` of the partial sums $\sum_{l<k}Z^n_i(l+1)$, read as a natural number via `toNat`. The value $\infty$ occurs only on a null set. The probability in the modulus bound is the outer measure of the event. The Brownian motion is indexed by $\mathbb R_{\ge0}$ via `toNNReal`.
-- source:
--   Atar–Ichiba 2024, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load-Balancing Model, https://arxiv.org/abs/2409.15121v1, proof of Lemma 4.4(ii) (second term of the expansion of S^n_i: IID summands, renewal CLT [Billingsley §17], with (2.11))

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

theorem lemma_4_4_ii_service_renewal_fclt {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω) :
    haveI := S.isProbability
    let R (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
      (((renewalCount (fun k => ∑ l ∈ Finset.range k, S.Z n i (l + 1) ω) t).toNat : ℝ) -
        S.mu n i * t) / Real.sqrt n
    (∀ (q : ℕ) (τ : Fin q → ℝ), (∀ j, 0 ≤ τ j) →
      TendstoInDistribution (fun (n : ℕ) ω j => R n ω (τ j)) atTop
        (fun ω j => Real.sqrt (H.mu i) * serviceSD S i * B (τ j).toNNReal ω) (fun _ => S.P) P') ∧
    (∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |R n ω s - R n ω t|} ≤ ENNReal.ofReal η) := by sorry

end RankBasedSDI.LoadBalancing
