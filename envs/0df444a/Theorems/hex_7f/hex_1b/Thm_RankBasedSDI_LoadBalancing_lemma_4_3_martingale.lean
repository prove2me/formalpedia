-- Prove2me | Theorems.hex_7f.hex_1b.Thm_RankBasedSDI_LoadBalancing_lemma_4_3_martingale
-- name    : RankBasedSDI.LoadBalancing.lemma_4_3_martingale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:04:01.464477+00:00
-- url     : https://prove2.me/theorems/7f1bf5d8-e92c-5695-a526-ad841803ff90
-- title:
--   Lemma 4.3 (martingale part): $\hat M^n_i$ is an $\mathcal F^n_t$-martingale
-- statement:
--   This is the martingale part of Lemma 4.3 of Atar–Ichiba.
--
--   Fix the $n$-th load-balancing system and a server $i\in[N]$. The history of the system is recorded by the tuple
--
--   $$
--   \mathcal S^n(t)=\big(E^n_j(t),A^n_j(t),D^n_j(t),X^n_j(t),T^n_j(t),\ j\in[N];\ A^n_0(t),\ \theta^n_{A^n_0(t)}\big),
--   $$
--
--   and the history filtration is
--
--   $$
--   \mathcal F^n_t=\sigma\{\mathcal I^n,\ \mathcal S^n(s),\ s\in[0,t]\},\qquad t\ge 0,
--   $$
--
--   where $\mathcal I^n=(X^n_j(0-),Z^n_j(0))_{j\in[N]}$ is the initial condition. Let $\hat A^n_i=n^{-1/2}A^n_i$ be the scaled number of load-balancing arrivals routed to server $i$. Let
--
--   $$
--   \hat P^n_i(t)=\hat\lambda^n_0\int_0^t p_{\mathcal R^n_i(s)}\,ds,\qquad \hat\lambda^n_0=n^{-1/2}\lambda^n_0,
--   $$
--
--   where $\mathcal R^n_i(s)$ is the rank of server $i$ in $X^n(s)$ and $p$ is the routing probability vector.
--
--   **Claim.** The process
--
--   $$
--   \hat M^n_i(t)=\hat A^n_i(t)-\hat P^n_i(t),\qquad t\ge0,
--   $$
--
--   is an $\{\mathcal F^n_t\}$-martingale: it is adapted and integrable, and $\mathbb E[\hat M^n_i(t)\mid\mathcal F^n_s]=\hat M^n_i(s)$ almost surely for $0\le s\le t$.
--
--   The compensator $\hat P^n_i$ reflects the routing rule: an arrival of the load-balancing stream is sent to the server of rank $r$ with probability $p_r$, independently of the past. This martingale is the source of the vanishing term $\hat M^n_i\to0$ in Lemma 4.4(iii) and of the second-moment bound $\mathbb E[\hat M^n_i(t)^2]\le n^{-1}\lambda^n_0t$.
--
--   **Formalization Note.** The filtration is any `Filtration ℝ≥0` whose $\sigma$-algebra at time $t$ equals `historySigma S n t`, which encodes $\mathcal F^n_t$ above. Here $\theta_{A^n_0(s)}$ is recorded as $\theta_{A^n_0(s)}+1$ when $A^n_0(s)\ge1$ and as $0$ before the first arrival. Time is indexed by $\mathbb R_{\ge0}$.
-- source:
--   Atar--Ichiba 2024, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load-Balancing Model, arXiv:2409.15121v1, Section 4.1, p. 11, Lemma 4.3 (first assertion) and its proof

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

/-- **Lemma 4.3 (martingale part)** (Atar–Ichiba, arXiv:2409.15121v1, §4.1, p. 11): for the history
filtration `Fⁿ_t = σ{ℐⁿ, 𝒮ⁿ(s), s ∈ [0, t]}`, the process `M̂ⁿᵢ = Âⁿᵢ − P̂ⁿᵢ` of (4.6) is an
`{Fⁿ_t}`-martingale. -/
theorem lemma_4_3_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (F : Filtration ℝ≥0 mΩ)
    (hF : ∀ t, F t = historySigma S n t) :
    Martingale (fun (t : ℝ≥0) ω => Mhat S n ω t i) F S.P := by sorry

end RankBasedSDI.LoadBalancing
