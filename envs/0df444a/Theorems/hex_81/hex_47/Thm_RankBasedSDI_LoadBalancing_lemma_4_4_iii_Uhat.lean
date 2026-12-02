-- Prove2me | Theorems.hex_81.hex_47.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii_Uhat
-- name    : RankBasedSDI.LoadBalancing.lemma_4_4_iii_Uhat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:45:49.946814+00:00
-- url     : https://prove2.me/theorems/81479ba8-4c52-5213-8224-b6dc28d31732
-- title:
--   Proof of Lemma 4.4(iii): the free netput processes $\hat U^n$ are C-tight
-- statement:
--   This is the step in the proof of Lemma 4.4(iii) of Atar and Ichiba asserting that the free (unreflected) scaled netput processes are C-tight.
--
--   For the $n$-th load-balancing system define, as in (4.8),
--   $$\hat U^n_i(t)=\hat X^n_i(0-)+\hat E^n_i(t)+\hat A^n_i(t)-\hat S^n_i(T^n_i(t))+\hat m^n_it,\qquad t\ge0,\ i\in[N].$$
--   Here $\hat X^n_i(0-)=n^{-1/2}X^n_i(0-)$ is the scaled initial queue length, $\hat E^n_i(t)=n^{-1/2}(E^n_i(t)-\lambda^n_it)$ the centred scaled exogenous arrivals, $\hat A^n_i=n^{-1/2}A^n_i$ the scaled routed arrivals, $\hat S^n_i(t)=n^{-1/2}(S^n_i(t)-\mu^n_it)$ the centred scaled potential service process, $T^n_i$ the busy time, and $\hat m^n_i=\hat\lambda^n_i-\hat\mu^n_i$. Under the heavy-traffic scaling and the initial condition (IC$_0$), the sequence $(\hat U^n)_n$ of $\mathbb R^N$-valued processes is C-tight.
--
--   In the paper this combines four facts: the convergence in law of $\hat X^n(0-)$ from (IC$_0$); $\hat m^n_i\to m_i$; the C-tightness of $\hat E^n$ and $\hat S^n$ from the functional CLT of Lemma 4.4(ii), which passes to $\hat S^n_i\circ T^n_i$ because $T^n_i$ is 1-Lipschitz; and the C-tightness of $\hat A^n_i=\hat M^n_i+\hat P^n_i$. Combined with $(\hat X^n_i,\hat L^n_i)=\Gamma(\hat U^n_i)$ and the bounds (4.5), it yields C-tightness of $\hat L^n$ and $\hat X^n$.
--
--   **Formalization Note** C-tightness is `IsCTight` (the Jacod–Shiryaev VI.3.26 criterion with the $\ell^1$ norm), and $\hat U^n$ is the platform's `Uhat`.
-- source:
--   Atar & Ichiba, Rank-Based Stochastic Differential Inclusions and Diffusion Limits for a Load Balancing Model, arXiv:2409.15121v1, Section 4.1, proof of Lemma 4.4(iii) (p. 13): 'Hence, by the convergence in law of X^n(0-) assumed in (IC0) and the convergence m^n_i -> m_i ..., U^n_i are C-tight'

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

theorem lemma_4_4_iii_Uhat {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    IsCTight S.P (Uhat H) := by sorry

end RankBasedSDI.LoadBalancing
