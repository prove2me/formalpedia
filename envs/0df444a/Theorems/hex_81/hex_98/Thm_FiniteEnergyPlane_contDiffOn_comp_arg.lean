-- Prove2me | Theorems.hex_81.hex_98.Thm_FiniteEnergyPlane_contDiffOn_comp_arg
-- name    : FiniteEnergyPlane.contDiffOn_comp_arg
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T17:02:00.85023+00:00
-- url     : https://prove2.me/theorems/819822db-030f-5c35-8d90-09bcd0aaf523
-- title:
--   A periodic smooth function of the angle is smooth on the punctured plane
-- statement:
--   Let $F$ be a real normed space and let $f:\mathbb{R}\to F$ be $C^n$ ($n\le\infty$) and $1$-periodic. Then $z\mapsto f(\arg z/2\pi)$ is $C^n$ on $\mathbb{C}\setminus\{0\}$, even across the branch cut of $\arg$ on the negative real axis.
--
--   A loop $\varphi$ parametrised by $t\in\mathbb{R}/\mathbb{Z}$ thus gives the radially constant map $\Phi(z)=\varphi(\arg z/2\pi)$ on the punctured plane, with $\Phi(e^{2\pi i t})=\varphi(t)$. This map carries boundary data on the unit circle to a neighbourhood of it.
--
--   **Formalization Note** `Complex.arg` takes values in $(-\pi,\pi]$. Smoothness is `ContDiffOn ℝ n` on `{0}ᶜ` with `n : WithTop ℕ∞`.
-- source:
--   Standard

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open scoped Real ContDiff

/-- A `1`-periodic `C^n` map `f : ℝ → F`, read through the angle, `z ↦ f (arg z / 2π)`, is `C^n`
on `ℂ \ {0}`. -/
theorem contDiffOn_comp_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : ℝ → F} (hf : ContDiff ℝ n f) (hper : Function.Periodic f 1) :
    ContDiffOn ℝ n (fun z : ℂ => f (Complex.arg z / (2 * π))) {0}ᶜ := by
  sorry

end FiniteEnergyPlane
