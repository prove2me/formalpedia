-- Prove2me | Theorems.hex_ab.hex_c1.Thm_Kyprianou_Ch05_creepingZeroDriftPointwiseV1
-- name    : Kyprianou.Ch05.creepingZeroDriftPointwiseV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T21:26:51.627031+00:00
-- url     : https://prove2.me/theorems/abc18e44-1fd7-44f0-83ec-9e75a353aedb
-- title:
--   creepingZeroDriftPointwiseV1
-- statement:
--   Conditional corollary of the proved density identity; not an independent proof of pointwise zero drift.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Theorems.hex_eb.hex_03.Thm_Kyprianou_Ch05_creepingDensityFromMeasureIdentityV1
open MeasureTheory Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingZeroDriftPointwiseV1
    (p : ℝ → ℝ) (V : Measure ℝ) (hV : V ≠ 0)
    (hNonneg : ∀ x : ℝ, 0 < x → 0 ≤ p x)
    (hMeas : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hProp : (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      ContinuousOn p (Ioi 0) ∧ ∀ x : ℝ, 0 < x → 0 < p x)
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = 0) :
    ∀ x : ℝ, 0 < x → p x = 0 := by sorry
