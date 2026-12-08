-- Prove2me | Theorems.hex_cb.hex_40.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_bernoulli_ae
-- name    : BOLDSelect.Balance.bold_learns_optimality_conditions_bernoulli_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:23:18.653988+00:00
-- url     : https://prove2.me/theorems/cb409d42-44fd-5937-bb1b-ac151abec3ab
-- title:
--   Bernoulli BOLD: almost surely, a consistent run learns the optimality conditions
-- statement:
--   Theorems 3 and 4 of the paper for Bernoulli outputs, almost surely on the event that BOLD is consistent.
--
--   Let there be $M>2$ alternatives with Bernoulli outputs, so that $I(u;\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta}$, with distinct true means $0<\mu_x<1$; let $x^*$ be the alternative with the largest mean. Let $\{W^k_x\}$ be independent observations, $W^k_x$ distributed as Bernoulli with mean $\mu_x$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on these observations, from an arbitrary initial vector $\theta^0$. Then, almost surely, if every alternative is sampled infinitely often ($N^n_x\to\infty$ for all $x$):
--
--   1. the total balance condition (5) holds asymptotically,
--   $$
--   \sum_{x\neq x^*}\frac{I\big(\bar u^n_{x^*,x};\theta^n_{x^*}\big)}{I\big(\bar u^n_{x^*,x};\theta^n_x\big)}\longrightarrow1;
--   $$
--   2. the individual balance conditions (6) hold asymptotically: for all $y,z\neq x^*$,
--   $$
--   \frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}\longrightarrow1 .
--   $$
--
--   The consistency premise cannot be dropped for this family. By `bold_bernoulli_inconsistent_of_zero_mean`, a suboptimal alternative whose sample mean hits $0$ (its first observation is $0$ with positive probability) is never sampled again, as long as the current best sample mean stays interior. So the result is stated on the consistency event.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and the run is `IsBOLD Fam θ0 (W · · ω) (X · ω)` for every $\omega$. The family is $\theta\mapsto(1-p)\delta_0+p\,\delta_1$ with $p=\max(0,\min(1,\theta))$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Theorems 3 and 4, pp. 3374-3375 (total balance (5), individual balance (6)); Figure 1 (BOLD algorithm), p. 3372; Bernoulli family, conditioned on consistency (Theorem 1, p. 3374)

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimality_conditions_bernoulli_ae
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x ∧ μ x < 1)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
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
