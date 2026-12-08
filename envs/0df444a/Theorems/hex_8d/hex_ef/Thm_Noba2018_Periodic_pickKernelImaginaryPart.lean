-- Prove2me | Theorems.hex_8d.hex_ef.Thm_Noba2018_Periodic_pickKernelImaginaryPart
-- name    : Noba2018.Periodic.pickKernelImaginaryPart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:42:13.73938+00:00
-- url     : https://prove2.me/theorems/8defe6d6-35d9-59e9-a9cf-b25eefe5cfc2
-- title:
--   Pick kernel imaginary part
-- statement:
--   Determine the imaginary-part sign of the kernel on the complex upper half-plane.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem Noba2018.Periodic.pickKernelImaginaryPart (z : ℂ) (t : ℝ) (hz : 0 < z.im) (ht : 0 < t) :
    (z / (z+(t:ℂ))).im = t*z.im / Complex.normSq (z+(t:ℂ)) ∧
    0 < (z / (z+(t:ℂ))).im := by sorry
