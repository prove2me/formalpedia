-- Prove2me | Theorems.hex_4f.hex_18.Thm_RankBasedSDI_LoadBalancing_progressive_derivative
-- name    : RankBasedSDI.LoadBalancing.progressive_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:58:09.974312+00:00
-- url     : https://prove2.me/theorems/4f18c937-0eef-50ee-9271-e2dc42e623f2
-- title:
--   Progressively measurable a.e. derivative of a continuous adapted process
-- statement:
--   **A progressively measurable a.e. derivative of a continuous adapted process.**
--
--   Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0})$ be a filtered measurable space and let $P=(P(t))_{t\ge0}$ be an $\mathbb R^N$-valued process such that
--
--   1. for every $\omega$ and every coordinate $i$, the path $t\mapsto P_i(\omega,t)$ is continuous on $[0,\infty)$;
--   2. $P$ is adapted: $P(t)$ is $\mathcal F_t$-measurable for every $t\ge0$.
--
--   Then there is an $\mathbb R^N$-valued process $\beta$ that is progressively measurable with respect to $(\mathcal F_t)$ and has the following property. For every $\omega$ whose coordinate paths $P_i(\omega,\cdot)$ are Lipschitz on $[0,\infty)$, for Lebesgue-a.e. $t\ge0$ and all $i$,
--
--   $$
--   \frac{d}{dt}P_i(\omega,t)=\beta_i(\omega,t).
--   $$
--
--   In the proof of Proposition 4.1(ii) of Atar–Ichiba, the limit $P$ of the scaled cumulative drift $\hat P^{\#,n}$ is a.s. Lipschitz, and the rank-dependent drift $\beta$ of the limiting (SDIR) is the progressively measurable a.e. derivative of $P$ given by this result. The paper attributes this step to the proof of Theorem 3.4 of Atar–Budhiraja–Dramé.
--
--   **Formalization Note** Progressive measurability is Mathlib's `IsProgressive` for the filtration indexed by `ℝ≥0`. The derivative is a two-sided derivative (`HasDerivAt`) at a.e. $t$ in $[0,\infty)$; the exceptional set may depend on $\omega$.
-- source:
--   Atar–Ichiba, arXiv:2409.15121v1, §4.1, proof of Proposition 4.1(ii), paragraph "Now, P_i is a.s. Lipschitz and therefore a.s. a.e. differentiable ..." (citing Atar–Budhiraja–Dramé, proof of Theorem 3.4)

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

theorem progressive_derivative {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    (F : Filtration ℝ≥0 mΩ) (P : Ω → ℝ → Fin N → ℝ)
    (hcont : ∀ ω (i : Fin N), ContinuousOn (fun t => P ω t i) (Set.Ici 0))
    (hadapt : ∀ t : ℝ≥0, Measurable[F t] (fun ω => P ω t)) :
    ∃ β : Ω → ℝ → Fin N → ℝ, IsProgressive F (fun (t : ℝ≥0) ω => β ω t) ∧
      ∀ ω, (∀ i : Fin N, ∃ K : ℝ≥0, LipschitzOnWith K (fun t => P ω t i) (Set.Ici 0)) →
        ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), ∀ i : Fin N,
          HasDerivAt (fun s => P ω s i) (β ω t i) t := by sorry

end RankBasedSDI.LoadBalancing
