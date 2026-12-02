-- Prove2me | Theorems.hex_c4.hex_26.Thm_RankBasedSDI_LoadBalancing_scaled_tuple_regular
-- name    : RankBasedSDI.LoadBalancing.scaled_tuple_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:36:48.519827+00:00
-- url     : https://prove2.me/theorems/c4265505-66a5-5dd7-9dea-3c8d29c88867
-- title:
--   Regularity of the scaled processes: measurable marginals, a.s. càdlàg paths
-- statement:
--   **Regularity of the scaled processes.**
--
--   For the $n$-th load-balancing system consider the $5N$-dimensional process
--
--   $$
--   \mathcal Z^n(t) = \big(\hat X^n(t),\ \hat L^n(t),\ \hat E^n(t),\ \hat S^n(t),\ \hat P^{\#,n}(t)\big), \qquad t \ge 0,
--   $$
--
--   of Proposition 4.1(i). Then
--
--   1. for every $t \ge 0$, the random vector $\mathcal Z^n(t)$ is measurable;
--   2. almost surely, every coordinate of $t \mapsto \mathcal Z^n(t)$ is càdlàg on $[0,\infty)$, that is, right-continuous with left limits.
--
--   Indeed, $\hat X^n$ has càdlàg paths by assumption. $\hat L^n_i(t) = n^{-1/2}\mu^n_i(t - T^n_i(t))$ is continuous because the busy time $T^n_i$ is an integral of a bounded function. $\hat E^n_i$ and $\hat S^n_i$ are built from nondecreasing right-continuous counting processes (the Poisson stream and the potential service count). $\hat P^{\#,n}_i$ is $\lambda_0$-Lipschitz.
--
--   This places the laws of the prelimit processes on the Skorokhod space $D(\mathbb R_+, \mathbb R^{5N})$. It is the standing regularity behind the tightness and weak-convergence arguments of §4.1 (Propositions 4.1(i)–(iii)).
--
--   **Formalization Note** Measurability of $\hat P^{\#,n}(t)$ uses the joint measurability of $(\omega, s) \mapsto X^n(\omega, s)$, obtained from right-continuity of the paths. Càdlàg is the mission's `IsCadlag` (right-continuous at every $t \ge 0$, left limits at every $t > 0$).
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §2.1 (model, (2.1)–(2.8), (2.14)) and §4.1 ((4.1)–(4.3)); standing regularity used in Proposition 4.1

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

theorem scaled_tuple_regular {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (n : ℕ) :
    (∀ t : ℝ≥0, Measurable (fun ω => Fin.append (Fin.append (Fin.append (Fin.append
      (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t)) (PhatSharp H n ω t))) ∧
    ∀ᵐ ω ∂S.P, ∀ i : Fin (N + N + N + N + N), IsCadlag (fun t => Fin.append (Fin.append
      (Fin.append (Fin.append (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t))
      (PhatSharp H n ω t) i) := by sorry

end RankBasedSDI.LoadBalancing
