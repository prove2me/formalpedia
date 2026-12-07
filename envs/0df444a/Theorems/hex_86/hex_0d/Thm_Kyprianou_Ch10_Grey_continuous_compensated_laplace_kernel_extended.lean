-- Prove2me | Theorems.hex_86.hex_0d.Thm_Kyprianou_Ch10_Grey_continuous_compensated_laplace_kernel_extended
-- name    : Kyprianou.Ch10.Grey.continuous_compensated_laplace_kernel_extended
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:43:12.372156+00:00
-- url     : https://prove2.me/theorems/860d1d20-f039-5da4-9044-81bb8eb1c814
-- title:
--   The compensated Laplace kernel is continuous on the compact mass space
-- statement:
--   At zero the exponential remainder supplies the Gaussian coefficient; at infinity the two exponential terms vanish.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Lemmas

open Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.continuous_compensated_laplace_kernel_extended (q : ℝ) (hq : 0 < q) :
    Continuous (fun z : ℝ≥0∞ => if z = 0 then q*(q-1)/2 else if z = ⊤ then q-1 else
      (Real.exp (-(q*z.toReal)) - 1 + q * (1-Real.exp (-z.toReal))) / (1-Real.exp (-z.toReal))^2) := by sorry
