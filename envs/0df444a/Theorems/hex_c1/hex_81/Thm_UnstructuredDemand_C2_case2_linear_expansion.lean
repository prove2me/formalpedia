-- Prove2me | Theorems.hex_c1.hex_81.Thm_UnstructuredDemand_C2_case2_linear_expansion
-- name    : UnstructuredDemand.C2.case2_linear_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:01:00.538186+00:00
-- url     : https://prove2.me/theorems/c1817ddf-2d4a-52be-9f92-c11b2ec03b9e
-- title:
--   Case 2: asymptotic linearity of the individual-choice bias-corrected estimator
-- statement:
--   Under Assumption 3 and the rate condition $\hat\gamma-\gamma_0=o_p(n^{-1/4})$,
--
--   $$
--   \sqrt n(\hat\kappa^{bc}-\kappa_0)=\frac{1}{\sqrt n}\sum_{i=1}^{n}\zeta_i+o_p(1),\qquad \zeta_i=k_i(\gamma_0)-\kappa_0+c_i'\big(d_i-\sigma_i(\gamma_0)\big),
--   $$
--
--   with population weights $c_i=V_i(\gamma_0)^{-1}\dot\sigma_i(\gamma_0)H^{-1}\mathbb E[\dot k_i(\gamma_0)]$.
--
--   This is the statement that the terms $T_{2,n}$ (estimated minus population weights times centered choice residuals) and $T_{3,n}$ (the mean-value remainder) in the proof of Proposition 5 are both $o_p(1)$.
--
--   **Formalization Note** $\zeta_i$ is `zeta` from the definition `UnstructuredDemand_Case2Influence`; $o_p(1)$ is `StochLittleO` with rate $1$.
-- source:
--   Hong et al., From Unstructured Data to Demand Counterfactuals, arXiv:2601.05374v2, proof of Proposition 5, p. 50 (PDF 51)-52 (PDF 51-53): decomposition sqrt(n)(κ̂^{bc}-κ0)=T_{1,n}+T_{2,n}+T_{3,n} and negligibility of T_{2,n}, T_{3,n}

import Definitions.hex_a8.hex_2d.Def_UnstructuredDemand_Case2Influence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace UnstructuredDemand.C2

theorem case2_linear_expansion {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    StochLittleO μ (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) (fun _ ↦ 1) := by sorry

end UnstructuredDemand.C2
