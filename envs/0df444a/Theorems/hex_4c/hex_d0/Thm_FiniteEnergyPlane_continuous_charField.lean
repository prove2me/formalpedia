-- Prove2me | Theorems.hex_4c.hex_d0.Thm_FiniteEnergyPlane_continuous_charField
-- name    : FiniteEnergyPlane.continuous_charField
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T20:54:36.366123+00:00
-- url     : https://prove2.me/theorems/4cd03aa0-4a16-5058-ac6b-d9f3bf536119
-- title:
--   Continuity of the characteristic field of a spanning disk
-- statement:
--   For a $C^1$ map $e:\mathbb{C}\to\mathbb{R}^4$, the characteristic field
--   $$z\mapsto\big(\lambda_0(e(z))(\partial_t e(z)),\ -\lambda_0(e(z))(\partial_s e(z))\big)\in\mathbb{C}$$
--   is continuous, where $\lambda_0$ is the Liouville form.
--
--   Role: continuity of the characteristic field of a spanning disk, used to see that its nonvanishing is an open condition.
--
--   **Formalization Note** The characteristic field is `charField e`, $\mathbb{R}^4$ is `V 1`, and $C^1$ is `ContDiff ℝ 1 e`.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The characteristic field of a `C¹` map `e : ℂ → ℝ⁴` is continuous. -/
theorem continuous_charField (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : Continuous (charField e) := by
  sorry

end FiniteEnergyPlane
