-- Prove2me | Theorems.hex_60.hex_35.Thm_BOLDSelect_Balance_bold_learns_poisson_pics_optimal_allocation_on_consistency
-- name    : BOLDSelect.Balance.bold_learns_poisson_pics_optimal_allocation_on_consistency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:10:00.890643+00:00
-- url     : https://prove2.me/theorems/603505b1-d1da-5877-8314-ea4599a2fb7c
-- title:
--   Poisson BOLD learns the PICS-rate-maximizing allocation on the consistency event
-- statement:
--   For Poisson outputs, almost surely on the consistency event, BOLD's sampling proportions converge to the static allocation that maximizes the large-deviations rate (1) of the probability of incorrect selection.
--
--   Let there be $M>2$ alternatives with Poisson outputs of distinct positive means $\mu_x>0$ and a unique best alternative $x^*$, observed independently. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) from an arbitrary initial vector $\theta^0$, with sample counts $N^n_x$. For an allocation $\gamma>0$ let
--
--   $$
--   U_x(\gamma)=\exp\frac{\gamma_{x^*}\log\mu_{x^*}+\gamma_x\log\mu_x}{\gamma_{x^*}+\gamma_x},\qquad
--   E(\gamma)=\min_{x\neq x^*}\Big(\gamma_{x^*}\psi(U_x;\mu_{x^*})+\gamma_x\psi(U_x;\mu_x)\Big),
--   $$
--
--   with $\psi(v;\theta)=v\log(v/\theta)-v+\theta$. This $E(\gamma)$ is the exponent $\min_x G_x(\gamma)$ of (1) for Poisson outputs. Almost surely, on the event $\{N^n_x\to\infty\text{ for all }x\}$ there is an allocation $q$ with the following properties:
--
--   1. $q_x>0$ for all $x$ and $\sum_xq_x=1$;
--   2. $E(\beta)\le E(q)$ for every allocation $\beta>0$ with $\sum_x\beta_x=1$;
--   3. every static allocation $N_x(n)$ with $N_x(n)/n\to q_x$ satisfies
--   $$
--   -\frac1n\log\mathbb P\big(\exists x\neq x^*:\ \bar W^{N_{x^*}(n)}_{x^*}\le \bar W^{N_x(n)}_x\big)\ \longrightarrow\ E(q),
--   $$
--   where $\bar W^m_x$ is the mean of the first $m$ observations of $x$;
--   4. $N^n_x/n\to q_x$ for every $x$.
--
--   So BOLD learns the allocation with the fastest decay of the probability of incorrect selection, which is the paper's headline claim, here established for Poisson outputs on the consistency event.
--
--   **Formalization Note** The function $U$ is passed as an argument together with its defining equation. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$; `X · ω` is a BOLD run for every $\omega$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: large-deviations rate (1) of PICS (Glynn and Juneja 2004), p. 3369; Section 3: problem (2) and conditions (5)-(6), pp. 3370-3371; Section 4: concluding claim, p. 3375; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_poisson_pics_optimal_allocation_on_consistency
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω))
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = Real.exp ((γ xstar * Real.log (μ xstar) + γ x * Real.log (μ x)) /
      (γ xstar + γ x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / μ xstar) - U γ x + μ xstar) +
        γ x * (U γ x * Real.log (U γ x / μ x) - U γ x + μ x))
    ∀ᵐ ω ∂P, (∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop) →
      ∃ q : Fin M → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
        (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → E β ≤ E q) ∧
        (∀ N : Fin M → ℕ → ℕ, (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x))) →
          Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
            (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
              (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q))) ∧
        ∀ x : Fin M,
          Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (q x)) := by sorry

end BOLDSelect.Balance
