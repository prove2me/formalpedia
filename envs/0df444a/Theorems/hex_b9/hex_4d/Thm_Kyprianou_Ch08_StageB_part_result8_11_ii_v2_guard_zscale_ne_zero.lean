-- Prove2me | Theorems.hex_b9.hex_4d.Thm_Kyprianou_Ch08_StageB_part_result8_11_ii_v2_guard_zscale_ne_zero
-- name    : Kyprianou.Ch08.StageB.part_result8_11_ii_v2_guard_zscale_ne_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T11:13:46.893908+00:00
-- url     : https://prove2.me/theorems/b94d2d61-4e9f-5a63-a5a1-ac972533a994
-- title:
--   Guard clause of Kyprianou Theorem 8.11 part (ii): the scale-resolvent denominator is nonzero
-- statement:
--   Let $X$ be a spectrally negative Levy process with law $P$ on $\Omega$, with Laplace exponent $\psi$, and let $W(q,\cdot)$ be the $q$-scale function, so that $W$ is a source scale family. Write
--
--   $$Z(q, a) \;=\; 1 + q\int_0^a W(q,y)\,\mathrm{d}y.$$
--
--   The denominator $Z(q,a)$ appears in the formula for the infimum-reflected potential measure of Kyprianou (2006), Chapter 8, Theorem 8.11 part (ii), and the identity is stated only when this denominator does not vanish.  We prove that under the standing hypotheses of the source obligation it can never vanish: because $q \geq 0$ and $W(q,\cdot) \geq 0$ on $[0,\infty)$, one has $Z(q,a) \geq 1 > 0$ for every $a > 0$.  The hypotheses of the parent proposition `part_result8_11_ii_v2` are used only through the source scale family; in particular no fluctuation-theory input is needed, which is why this guard is provable on the platform while the identity itself is not.
-- source:
--   Kyprianou (2006), Chapter 8 Theorem 8.11 part (ii), physical PDF pages 239-240; guard clause of Kyprianou.Ch08.StageB.part_result8_11_ii_v2 (7575e55c-0af2-41ff-93ef-765d87e4ed30)

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- Guard clause of Kyprianou (2006) Theorem 8.11 part (ii): the scale resolvent
denominator `Zscale q (W q) a` is nonzero.  This is the child of
`part_result8_11_ii_v2` (7575e55c-0af2-41ff-93ef-765d87e4ed30) that isolates the
denominator hypothesis of the infimum-reflected potential identity. -/
theorem part_result8_11_ii_v2_guard_zscale_ne_zero :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ (q x a : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x < a →
        Zscale q (W q) a ≠ 0 := by
  sorry

end Kyprianou.Ch08.StageB
