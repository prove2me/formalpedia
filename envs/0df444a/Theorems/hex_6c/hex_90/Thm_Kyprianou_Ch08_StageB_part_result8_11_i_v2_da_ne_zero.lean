-- Prove2me | Theorems.hex_6c.hex_90.Thm_Kyprianou_Ch08_StageB_part_result8_11_i_v2_da_ne_zero
-- name    : Kyprianou.Ch08.StageB.part_result8_11_i_v2_da_ne_zero
-- status  : Open
-- author  : @pageman
-- created : 2026-12-01T11:13:33.874452+00:00
-- url     : https://prove2.me/theorems/6c904b0a-a497-55bc-b0f8-23e63ab63d9b
-- title:
--   Kyprianou Theorem 8.11 part (i), nonzero right-derivative branch: the supremum-reflected potential measure is the explicit scale resolvent
-- statement:
--   Let $X$ be a spectrally negative Levy process with law $P$ on $\Omega$, with Laplace exponent $\psi$ and a source scale family $W$, i.e. $W(q,\cdot)$ is the $q$-scale function for every $q \geq 0$. Fix a discount $q \geq 0$, a level $a > 0$ and a starting level $0 \leq x < a$. Reflect the path at its running supremum, $Y^x_t = \max\{x,\bar X_t\} - X_t$, and kill it at its first strict upcrossing of $a$. Its $q$-potential measure is the measure $U$ characterised by
--
--   $$U(A) \;=\; \int_0^{\infty} e^{-qt}\, \mathbb{P}\bigl(\omega : t < \tau_a^{+}(Y^x),\; Y^x_t \in A\bigr)\, dt, \qquad A \in \mathcal{B}(\mathbb{R}).$$
--
--   Write $W(q,\cdot) = V$ and let $V'(a+)$ be the right derivative of $V$ at $a$. If $V'(a+) \neq 0$, then the potential measure is known explicitly: it is the atom at the origin together with an absolutely continuous part on $(0,a)$,
--
--   $$U \;=\; \frac{W(q,a-x)\,W(q,0)}{V'(a+)}\, \delta_0 \;+\; \Bigl( W(q,a-x)\,\frac{V'(y+)}{V'(a+)} - W(q,y-x) \Bigr)\, dy \;\big|_{\,(0,a)}.$$
--
--   In particular the atom at the origin has mass $W(q,a-x)W(q,0)/V'(a+)$, and the continuous part has density $W(q,a-x)V'(y+)/V'(a+) - W(q,y-x)$, which is understood as $0$ where the bracket is negative. This is the nonzero-denominator half of the reflected-potential identity of Kyprianou (2006), Chapter 8; the complementary zero-derivative case is stated separately as `technicalZeroDerivativeReflectedPotential`.
--
--   Formalization note: the potential measure is pinned down by its values on all Lebesgue-measurable sets, so the conclusion is a uniqueness statement about the potential measure. The right derivative is taken with respect to the upper set $[a,\infty)$.
-- source:
--   Kyprianou (2006), Chapter 8 Theorem 8.11 part (i), physical PDF pages 239; branch split of Kyprianou.Ch08.StageB.part_result8_11_i_v2 (847c430f), nonzero right-derivative case

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- Nonzero-derivative branch of Kyprianou (2006) Theorem 8.11 part (i): the
supremum-reflected killed potential measure is the explicit scale resolvent.
Mirror image of the zero-derivative branch `technicalZeroDerivativeReflectedPotential`. -/
theorem part_result8_11_i_v2_da_ne_zero :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ (q x a : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x < a →
      derivWithin (W q) (Set.Ici a) a ≠ 0 →
      ∀ U : Measure ℝ,
        IsSupremumReflectedPotential P D.X q x a U →
        U = supremumReflectedScaleResolvent W q x a := by
  sorry

end Kyprianou.Ch08.StageB
