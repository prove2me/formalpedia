-- Prove2me | Theorems.hex_6d.hex_dc.Thm_FiniteEnergyPlane_contDiff_of_contDiff_comp_of_injective_fderiv
-- name    : FiniteEnergyPlane.contDiff_of_contDiff_comp_of_injective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T11:47:18.160204+00:00
-- url     : https://prove2.me/theorems/6ddcfd2d-bc90-5a98-99e7-b68101851c48
-- title:
--   Smoothness of a path in the parameter plane of an immersion
-- statement:
--   Let $F$ be a finite-dimensional real normed space, $e:\mathbb{C}\to F$ smooth, and $c:\mathbb{R}\to\mathbb{C}$ continuous such that $De(c(t))$ is injective for every $t$. If $t\mapsto e(c(t))$ is smooth, then $c$ is smooth.
--
--   Role: a loop on an immersed surface that is smooth in the ambient space has a smooth parameter loop; this applies to the boundary loop of a disk with boundary on an embedded disk.
--
--   **Formalization Note** Smooth is `ContDiff ℝ ∞`; injectivity of the derivative is `Function.Injective (fderiv ℝ e (c t))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A continuous path `c` in the parameter plane of a smooth immersion `e` is smooth as soon as
its image path `e ∘ c` is smooth (it suffices that `De` is injective at the points `c t`). -/
theorem contDiff_of_contDiff_comp_of_injective_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (e : ℂ → F) (he : ContDiff ℝ ∞ e) (c : ℝ → ℂ)
    (hc : Continuous c) (hinj : ∀ t, Function.Injective (fderiv ℝ e (c t)))
    (hec : ContDiff ℝ ∞ (fun t => e (c t))) : ContDiff ℝ ∞ c := by
  sorry

end FiniteEnergyPlane
