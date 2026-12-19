-- Prove2me | Theorems.hex_af.hex_8f.Thm_PriorAgnosticAgg_regret_avg_uniform_prior_le
-- name    : PriorAgnosticAgg.regret_avg_uniform_prior_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:48:26.512481+00:00
-- url     : https://prove2.me/theorems/af8fa91c-2cfb-536d-9878-5317d5cbcafd
-- title:
--   Simple averaging, uniform prior, any CI structure: $L\le(\theta_2-\theta_1)^2/16$
-- statement:
--   **Simple averaging under a uniform prior, arbitrary signal spaces.** Let $(\Theta,\pi)$ be any conditionally independent information structure (Section 2) with state space $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$ and arbitrary signal spaces, and suppose the prior is uniform: $\Pr[\theta=\theta_2]=\tfrac12$. Let $x_i=\mathbb E[\theta\mid s_i]$ be the experts' reports. Then the regret of the simple average satisfies
--   $$L\Bigl(\tfrac{x_1+x_2}{2}\ \Big|\ \Theta,\pi\Bigr)\ \le\ \frac{(\theta_2-\theta_1)^2}{16}\ \le\ \frac1{16}.$$
--
--   This is the upper half of the "Simple Averaging, $0.0625$" entries of Tables 2 and 4, for every conditionally independent structure with uniform prior. The bound is attained, for example with $\Theta=\{0,1\}$, one perfectly informed expert and one uninformed expert.
--
--   **Formalization Note** `regret f I` is the platform's regret $L(f\mid\Theta,\pi)$ of an instance `I`. The prior $\Pr[\theta=\theta_2]$ is `I.law.real {p | p.1 = true}`.
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); Lemma 3.3 (reduction to binary signals)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem regret_avg_uniform_prior_le (I : Instance.{u}) (hCI : I.IsCI)
    (hpr : I.law.real {p | p.1 = true} = 1/2) :
    regret (fun x₁ x₂ => (x₁ + x₂) / 2) I ≤ (I.θ₂ - I.θ₁) ^ 2 / 16 := by sorry
end PriorAgnosticAgg
