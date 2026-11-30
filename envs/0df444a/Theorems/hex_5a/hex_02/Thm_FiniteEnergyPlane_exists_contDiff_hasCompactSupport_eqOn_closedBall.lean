-- Prove2me | Theorems.hex_5a.hex_02.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_eqOn_closedBall
-- name    : FiniteEnergyPlane.exists_contDiff_hasCompactSupport_eqOn_closedBall
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T14:42:40.476251+00:00
-- url     : https://prove2.me/theorems/5a025af8-63e0-45d5-ba69-cf04e17b5dac
-- title:
--   Smooth compactly supported extension from the closed unit disk
-- statement:
--   Let $F$ be a real Banach space and let $f:\mathbb{C}\to F$ be smooth on the closed unit disk $\overline{D}=\{|z|\le 1\}$ (derivatives at boundary points taken within $\overline{D}$). Then there is a smooth function $g:\mathbb{C}\to F$ with compact support such that
--   $$g(z)=f(z)\qquad\text{for all } |z|\le 1.$$
--
--   Role: smooth data given only on the closed disk can be treated as smooth compactly supported data on the whole plane, so that whole-plane integral operators apply to it.
--
--   **Formalization Note** Smoothness on the closed disk is `ContDiffOn ℝ ∞ f (closedBall 0 1)`; the conclusion is `ContDiff ℝ ∞ g`, `HasCompactSupport g` and `EqOn g f (closedBall 0 1)`. The target type `F` lives in `Type` (universe 0).
-- source:
--   Standard (smooth functions on a closed disk); used for the disk Riemann–Hilbert problem in U. Hryniewicz, J. Symplectic Geom. 12 (2014), § 3

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

/-- Every function `f : ℂ → F` into a real Banach space that is smooth on the closed unit disk
agrees there with a smooth compactly supported function on `ℂ`. -/
theorem exists_contDiff_hasCompactSupport_eqOn_closedBall {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℂ → F) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ g : ℂ → F, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
