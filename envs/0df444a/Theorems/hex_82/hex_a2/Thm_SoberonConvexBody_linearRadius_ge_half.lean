-- Prove2me | Theorems.hex_82.hex_a2.Thm_SoberonConvexBody_linearRadius_ge_half
-- name    : SoberonConvexBody.linearRadius_ge_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:18.246438+00:00
-- url     : https://prove2.me/theorems/82a2ed7b-16c9-531b-bcad-2de2188c26fc
-- title:
--   Soberon Convex Body: linear Radius ge half
-- statement:
--   Under a sup-norm bound for the perturbation, every radial radius is at
--   least `1/2`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L74-L91
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L74-L91

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.linearRadius_ge_half
    {tau eps M : ℝ} (_hM : 0 ≤ M)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2) (x : E4) :
    (1 / 2 : ℝ) ≤
      1 + (eps / 4) * angularPerturbation tau (direction x) := by sorry
