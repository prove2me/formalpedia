-- Prove2me | Theorems.hex_c1.hex_79.Thm_UnstructuredDemand_C2_zeta_version
-- name    : UnstructuredDemand.C2.zeta_version
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:01:00.722648+00:00
-- url     : https://prove2.me/theorems/c179e60a-6526-5cc7-827b-9e9ab5f6e4c7
-- title:
--   Case 2: the influence summands are i.i.d., centered, with variance (30)
-- statement:
--   Under Assumption 3, let $\zeta_i=k_i(\gamma_0)-\kappa_0+c_i'(d_i-\sigma_i(\gamma_0))$ be the influence summand of individual $i$. Then there are measurable random variables $X_0,X_1,\dots$ such that:
--
--   1. $X_0,X_1,\dots$ are i.i.d.;
--   2. $X_0$ is square integrable with $\mathbb E X_0=0$;
--   3. $\mathbb E X_0^2=V^{bc}$, where
--   $$V^{bc}=\operatorname{Var}(k_i(\gamma_0))+\mathbb E[\dot k_i(\gamma_0)]'H^{-1}\mathbb E[\dot k_i(\gamma_0)]$$
--   is the variance (30);
--   4. $\zeta_i=X_i$ almost surely for every $i$.
--
--   This is the content of "Term $T_{1,n}$ is asymptotically $N(0,V^{bc})$" in the proof of Proposition 5. The cross term vanishes because $\mathbb E[d_i-\sigma_i(\gamma_0)\mid x_i]=0$. The quadratic term reduces to $h'H^{-1}h$ because the conditional covariance of the choices is $V_i(\gamma_0)$ and $\mathbb E[\dot\sigma_i'V_i^{-1}\dot\sigma_i]=H$.
--
--   **Formalization Note** $\zeta_i$ is `zeta` from the definition `UnstructuredDemand_Case2Influence`. A measurable i.i.d. version is needed because $\zeta_i$ involves pointwise derivatives that exist only almost surely.
-- source:
--   Hong et al., From Unstructured Data to Demand Counterfactuals, arXiv:2601.05374v2, proof of Proposition 5, p. 50 (PDF 51): term T_{1,n} = n^{-1/2} sum_i (k_i(γ0)-κ0+c_i'(d_i-σ_i(γ0))) is asymptotically N(0,V^{bc}), with V^{bc} from (30)

import Definitions.hex_a8.hex_2d.Def_UnstructuredDemand_Case2Influence

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace UnstructuredDemand.C2

theorem zeta_version {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ) :
    ∃ X : ℕ → Ω → ℝ, (∀ k, Measurable (X k)) ∧ iIndepFun X μ ∧
      (∀ k, IdentDistrib (X k) (X 0) μ μ) ∧ MemLp (X 0) 2 μ ∧ ∫ w, X 0 w ∂μ = 0 ∧
      ∫ w, X 0 w ^ 2 ∂μ = case2Variance E μ ∧ ∀ i, zeta E μ i =ᵐ[μ] X i := by sorry

end UnstructuredDemand.C2
