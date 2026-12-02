-- Prove2me | Theorems.hex_93.hex_6b.Thm_SmoothAmbEq_Gaussian_step_3_uniform_integrability_measurable
-- name    : SmoothAmbEq.Gaussian.step_3_uniform_integrability_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:02:09.152062+00:00
-- url     : https://prove2.me/theorems/936b2533-0bfb-5b7f-af9f-7b10a551b550
-- title:
--   Uniform integrability of the averaged generator (Step 3, measurable strategies)
-- statement:
--   Assume the hypotheses of Theorem 5.5. Let $\pi\in\Pi$ be an admissible feedback strategy which is, in addition, **Borel measurable** as a function $(t,x,\beta)\mapsto\pi(t,x,\beta)$ on $\mathbb R^3$, and let $(t,x,\beta)\in[0,T)\times\mathbb R^2$. There exists $\tilde t\in(t,T)$ such that, for all $z\in\mathbb R$, the family
--
--   $$\Big\{\frac1h\int_t^{t+h}\mathcal A^{z,\pi}g^z(s,X^{z,\pi}_s,\beta^z_s)\,ds\Big\}_{0<h<\tilde t-t}$$
--
--   is uniformly integrable, where $X^{z,\pi}$ and $\beta^z$ are the inside wealth and posterior-mean processes started at $X_t=x$, $\beta^z_t=\beta$, $g^z$ is the candidate value function (5.8) and $\mathcal A^{z,\pi}$ is the generator (5.7).
--
--   This is Step 3 of the proof of Theorem 5.5 (the Gaussian instance of Assumption 4.2 of the verification theorem), which allows the limit $h\to0^+$ to be taken inside the expectation of the averaged generator. Measurability of feedback strategies is implicit in the source (it is needed for $\pi(s,X_s,\beta_s)$ to be a process at all); the milestone formalization `step_3_uniform_integrability` quantifies over arbitrary functions $\pi$, for which the averaged generator need not be measurable.
--
--   **Formalization Note** Identical to `SmoothAmbEq.Gaussian.step_3_uniform_integrability` except for the extra hypothesis `hπm`, the Borel measurability of the uncurried strategy. $\tilde t$ is chosen before $z$; uniform integrability is Mathlib's `UniformIntegrable` with exponent $1$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, p. 40, Appendix G (proof of Theorem 5.5), Step 3; Definition 5.1 (5.4)-(5.5), p. 15; Lemma C.1 (C.4), p. 25

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, Step 3, p. 40, for Borel-measurable feedback strategies. Under the hypotheses of
Theorem 5.5, let `π ∈ Π` be Borel measurable and `(t, x, β) ∈ [0, T) × ℝ²`. There exists
`t̃ ∈ (t, T)` such that for all `z ∈ ℝ` the family
`{(1/h) ∫_t^{t+h} 𝒜^{z,π} g^z(s, X^{z,π}_s, β^z_s) ds}_{0 < h < t̃ - t}` is uniformly integrable
for the wealth started at `(t, x, β)`. -/
theorem step_3_uniform_integrability_measurable (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (π : Strategy) (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2))
    (hπ : Admissible M P W π) (t : ℝ) (ht : t ∈ Ico 0 M.T) (x β : ℝ) :
    ∃ tt ∈ Ioo t M.T, ∀ z : ℝ, ∀ X : ℝ → Ω → ℝ, IsInsideWealth M P W π z t x β X →
      UniformIntegrable
        (fun h : Ioo (0 : ℝ) (tt - t) => fun ω => (1 / (h : ℝ)) *
          ∫ s in t..t + h, gen M z (π s (X s ω) (betaZ M W z t β s ω)) (gz M c z) s (X s ω)
            (betaZ M W z t β s ω))
        1 P := by sorry

end SmoothAmbEq.Gaussian
