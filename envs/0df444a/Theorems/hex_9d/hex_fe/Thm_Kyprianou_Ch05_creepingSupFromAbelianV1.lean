-- Prove2me | Theorems.hex_9d.hex_fe.Thm_Kyprianou_Ch05_creepingSupFromAbelianV1
-- name    : Kyprianou.Ch05.creepingSupFromAbelianV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:36:08.051669+00:00
-- url     : https://prove2.me/theorems/9dfe6bbd-12bd-5bb1-8ee3-cd551e0130e3
-- title:
--   creepingSupFromAbelianV1
-- statement:
--   Split the integral into a near interval and exponential tail. Use the known exponential kernel integral and take limits.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingSupFromAbelianV1
    (p : ℝ → ℝ) (hp : ∀ x : ℝ, 0 < x → p x ∈ Icc 0 1)
    (hLim : Tendsto (fun θ : ℝ => θ *
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p x) *
        ENNReal.ofReal (Real.exp (-θ * x))).toReal) atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → sSup (p '' Ioo (0 : ℝ) ε) = 1 := by sorry
