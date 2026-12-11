-- Prove2me | Theorems.hex_d0.hex_43.Thm_FiniteEnergyPlane_diskArea_lt_top
-- name    : FiniteEnergyPlane.diskArea_lt_top
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:47:57.82698+00:00
-- url     : https://prove2.me/theorems/d043be25-5f3b-5dc3-b000-8807bfdb41df
-- title:
--   The positive symplectic area of a C1 disk is finite
-- statement:
--   Let $e:\mathbb{C}\to\mathbb{R}^4$ be of class $C^1$. Then
--   $$\int_{D}\max\big(\omega_0(\partial_s e,\partial_t e),0\big)\,ds\,dt<\infty,$$
--   where $D$ is the open unit disk and $\omega_0$ the standard symplectic form.
--
--   Role: makes the energy bound in terms of the area of a spanning disk a real number.
--
--   **Formalization Note** The integral is `diskArea e` (an extended nonnegative real); the conclusion is `diskArea e < ⊤`.
-- source:
--   Elementary measure theory

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The positive `dλ₀`-area of a `C¹` map on the unit disk is finite. -/
theorem diskArea_lt_top (e : ℂ → V 1) (he : ContDiff ℝ 1 e) : diskArea e < ⊤ := by
  sorry

end FiniteEnergyPlane
