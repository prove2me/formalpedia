-- Prove2me | Theorems.hex_92.hex_34.Thm_Helfgott_integral_norm_sq_flineDG_book
-- name    : Helfgott.integral_norm_sq_flineDG_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:14:17.767677+00:00
-- url     : https://prove2.me/theorems/92340e77-9eff-5dc9-9ea2-2498af7f0b27
-- title:
--   Plancherel mass of the derivative
-- statement:
--   Under $\mathrm{PlancherelData}(\varphi,C,c)$, $\int_{\mathbb R}|F'(t)|^2\,dt=2\pi\int_0^{\infty}(\log v)^2|\varphi(v)|^2\,dv$. With $\varphi=\eta$ the right side is $2\pi\cdot0.1707$: the log moment of the Gaussian profile, bounded in the companion node.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherelGen.integral_norm_sq_flineDG

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
open Complex MeasureTheory Set Filter FourierTransform
open scoped Real ContDiff SchwartzMap

namespace Helfgott

theorem integral_norm_sq_flineDG_book {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) :
    ∫ t, ‖flineDG φ t‖ ^ 2 = 2 * π * ∫ v in Set.Ioi (0 : ℝ), Real.log v ^ 2 * ‖φ v‖ ^ 2 := by sorry

end Helfgott
