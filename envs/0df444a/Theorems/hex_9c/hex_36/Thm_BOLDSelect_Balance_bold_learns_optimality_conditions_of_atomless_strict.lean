-- Prove2me | Theorems.hex_9c.hex_36.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_of_atomless_strict
-- name    : BOLDSelect.Balance.bold_learns_optimality_conditions_of_atomless_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:03:43.448301+00:00
-- url     : https://prove2.me/theorems/9c365a69-520b-53a2-8fce-b92797d82bd0
-- title:
--   BOLD learns the optimality conditions (5)-(6): continuous sampling distributions
-- statement:
--   BOLD learns the optimality conditions (5)–(6), almost surely, for continuous sampling distributions: Theorems 3 and 4 of the source together.
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with pairwise distinct means and a unique best alternative $x^*$. Suppose:
--
--   1. the standing parameter-space convention and Assumptions 1–3 of the source hold;
--   2. each derivative $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain, for every $q\in\Theta_z$, so that the solution of (10) is unique;
--   3. every $F_x$ is continuous ($F_x(\{c\})=0$ for all $c$), and the initial estimates are generic ($\theta^0_y\ne\mu_x$ for $x\ne y$).
--
--   Run BOLD (Figure 1) on independent samples. Then, almost surely,
--
--   1. (total balance) $\displaystyle\sum_{x\ne x^*}\frac{I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})}{I_x(u^n_{x^*,x};\theta^n_x)}\to1$;
--   2. (individual balance) $\Gamma^n_{x^*,y}/\Gamma^n_{x^*,z}\to1$ for all $y,z\ne x^*$.
--
--   This is the conclusion of the mission's main theorem ("BOLD is guaranteed to learn the solution to the large deviations optimality conditions", p. 3375). The source states it under Assumptions 1–4. Here it holds under Assumptions 1–3, continuity of the sampling distributions, and strict monotonicity of $D$.
--
--   **Formalization Note** Continuity of $F_x$ is formalised as atomlessness. Compared with the version under local non-degeneracy (`hReg`), that hypothesis is replaced by continuity of the sampling distributions, which is the setting in which the source says Assumption 3's pathological case has probability zero (p. 3374). Assumption 4 is not used.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorems 3-4, pp. 3374-3375, and the closing sentence of §4 ('BOLD is guaranteed to learn the solution to the large deviations optimality conditions'); discussion of Assumption 3, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimality_conditions_of_atomless_strict
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
