-- Prove2me | Theorems.hex_d1.hex_7c.Thm_SmoothAmbEq_Gaussian_step_4_moment_bound_measurable
-- name    : SmoothAmbEq.Gaussian.step_4_moment_bound_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:30:49.857982+00:00
-- url     : https://prove2.me/theorems/d17cbf02-c8d1-5a6c-a8af-c3558963461c
-- title:
--   Posterior second-moment bound for the weighted averaged generator (Appendix G, Step 4, $\alpha\ge1$)
-- statement:
--   Assume the hypotheses of Theorem 5.5 and, in addition, $\alpha\ge1$ (so that $\phi$ is concave). Let $\pi\in\Pi$ be Borel measurable in $(t,x,\beta)$ and let $(t,x,\beta)\in[0,T)\times\mathbb R^2$. There exist $\tilde t\in(t,T)$ and $C<\infty$ such that, for all $h\in(0,\tilde t-t)$,
--
--   $$\mathbf E\left[\left(\phi'\big(g^Z(t,x,\beta)\big)\,\mathbf E\Big[\frac1h\int_t^{t+h}\mathcal A^{Z,\pi}g^Z(u,X^{Z,\pi}_u,\beta^Z_u)\,du\,\Big|\,Z\Big]\right)^2\,\Big|\,\beta_t=\beta\right]\le C,$$
--
--   where, given $\beta_t=\beta$, the drift $Z$ has the posterior law $N(\beta,\zeta(t))$, $X^{z,\pi}$ and $\beta^z$ are the inside processes started at $(t,x,\beta)$, $g^z$ is the candidate value function (5.8), $\mathcal A^{z,\pi}$ the generator (5.7), and $\phi'(u)=(-u)^{\alpha-1}$.
--
--   This is the second-moment estimate of Step 4 of the proof of Theorem 5.5. By the de la Vallée-Poussin criterion it yields the uniform integrability, under the posterior, of the weighted averaged generators that enter the first-order expansion of $J(t,x,\beta,\pi_{t,h})$ in the concave case.
--
--   **Formalization Note** The outer posterior expectation is a lower Lebesgue integral of `ENNReal.ofReal` of the square, so no measurability in $z$ is asserted. The inner expectation uses the solution `insideWealth` chosen in the definition of the inside value. $\tilde t$ and $C$ do not depend on $h$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, p. 41, Appendix G (proof of Theorem 5.5), Step 4 (display bounding sup_h E[(phi'(g^Z) E[(1/h) int A g | Z])^2 | beta_t = beta])

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, Step 4, p. 41, quantitative part, for Borel-measurable strategies and `α ≥ 1`:
there are `t̃ ∈ (t, T)` and `C` such that for all `h ∈ (0, t̃ - t)`
`E[(φ'(g^Z(t, x, β)) E[(1/h) ∫_t^{t+h} 𝒜^{Z,π} g^Z du | Z])² | β_t = β] ≤ C`, the outer expectation
over the posterior `Z ∼ N(β, ζ(t))`, written as a lower Lebesgue integral. -/
theorem step_4_moment_bound_measurable (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (hα1 : 1 ≤ M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P)
    (π : Strategy) (hπm : Measurable (fun q : ℝ × ℝ × ℝ => π q.1 q.2.1 q.2.2))
    (hπ : Admissible M P W π) (t : ℝ) (ht : t ∈ Ico 0 M.T) (x β : ℝ) :
    ∃ tt ∈ Ioo t M.T, ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < tt - t →
      ∫⁻ z, ENNReal.ofReal ((M.φ' (gz M c z t x β) *
          ∫ ω, (1 / h) * (∫ s in t..t + h,
            gen M z (π s (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) (gz M c z) s
              (insideWealth M P W π z t x β s ω) (betaZ M W z t β s ω)) ∂P) ^ 2)
        ∂(posterior M t β) ≤ ENNReal.ofReal C := by sorry

end SmoothAmbEq.Gaussian
