-- Prove2me | Theorems.hex_85.hex_86.Thm_FiniteEnergyPlane_contDiff_charField
-- name    : FiniteEnergyPlane.contDiff_charField
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:31:49.557422+00:00
-- url     : https://prove2.me/theorems/8586336c-c20b-5f18-b2dd-e0362a96a4be
-- title:
--   Smoothness of the characteristic field of a smooth disk
-- statement:
--   If $e:\mathbb{C}\to\mathbb{R}^4$ is smooth, then its characteristic field $V_e$ on the parameter plane, $(ds\wedge dt)(V_e,\cdot)=e^*\lambda_0$, is smooth.
--
--   A basic regularity fact for characteristic foliations of disks in $\mathbb{R}^4$.
--
--   **Formalization Note** The characteristic field is `charField e`, smoothness is `ContDiff ℝ ∞`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- The characteristic field of a smooth disk is smooth. -/
theorem contDiff_charField (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (charField e) := by
  sorry

end FiniteEnergyPlane
