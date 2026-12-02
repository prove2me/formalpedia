-- Prove2me | Theorems.hex_cc.hex_0c.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Mhat_second_moment
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_iii_Mhat_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:24:03.671198+00:00
-- url     : https://prove2.me/theorems/cc0c5736-8818-5e2b-bc92-6382905e4536
-- title:
--   Lemma 4.4(iii): second-moment bound for $\hat M^n_i(t)$
-- statement:
--   **Second-moment bound for the routing martingale** (the estimate in the proof of Lemma 4.4(iii)).
--
--   For the $n$-th system, server $i \in [N]$ and $t \ge 0$, let $\hat M^n_i(t) = \hat A^n_i(t) - \hat P^n_i(t)$ be the martingale of Lemma 4.3, where $\hat A^n_i = n^{-1/2} A^n_i$ is the rescaled number of load-balancing arrivals routed to server $i$ and $\hat P^n_i(t) = \hat\lambda^n_0 \int_0^t p_{\mathcal R^n_i(s)}\,ds$ is its compensator, with $\hat\lambda^n_0 = n^{-1/2}\lambda^n_0$. Then $\hat M^n_i(t)$ is square integrable and
--
--   $$
--   E\big[\hat M^n_i(t)^2\big] \;\le\; n^{-1}\lambda^n_0\, t .
--   $$
--
--   This combines Lemma 4.3 with the calculation in the proof of Lemma 4.4(iii). The optional quadratic variation is $[\hat M^n_i](t) = n^{-1}A^n_i(t)$, and
--
--   $$
--   E\big[n^{-1}A^n_i(t)\big] = n^{-1}\lambda^n_0 \int_0^t E\big[p_{\mathcal R^n_i(s)}\big]\,ds \le n^{-1}\lambda^n_0\, t ,
--   $$
--
--   since $p_r \le 1$. Under the heavy-traffic scaling $\hat\lambda^n_0 \to \lambda_0$ the right-hand side is of order $n^{-1/2}$. This is the input that makes $\hat M^n_i \to 0$ in probability.
--
--   **Formalization Note** For $n = 0$ the scaled processes are $0$ (division by $\sqrt 0 = 0$ in Lean), and the bound reads $0 \le 0$.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Lemma 4.4(iii) (display E[n^{-1}A^n_i(t)] ≤ n^{-1}(λ_0+1)n^{1/2}t, with Lemma 4.3: [M̂^n_i](t) = n^{-1}A^n_i(t))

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

theorem lemma_4_4_iii_Mhat_second_moment {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => Mhat S n ω t i ^ 2) S.P ∧
      ∫ ω, Mhat S n ω t i ^ 2 ∂S.P ≤ (n : ℝ)⁻¹ * (S.lam0 n : ℝ) * t := by sorry

end RankBasedSDI.LoadBalancing
