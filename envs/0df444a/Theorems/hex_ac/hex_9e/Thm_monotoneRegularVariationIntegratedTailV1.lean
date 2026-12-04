-- Prove2me | Theorems.hex_ac.hex_9e.Thm_monotoneRegularVariationIntegratedTailV1
-- name    : monotoneRegularVariationIntegratedTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:43:05.71982+00:00
-- url     : https://prove2.me/theorems/ac9e5ff7-0060-5da3-a04f-6b20dd238d93
-- title:
--   Karamata tail integral for a monotone regularly varying function
-- statement:
--   For a measurable positive, nonincreasing function regularly varying at infinity with index rho less than minus one, its integrated right tail is asymptotic to x times the original function divided by minus (rho+1), and has regular variation index rho+1.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.16; integrated regular variation

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem monotoneRegularVariationIntegratedTailV1
    (f : Real → Real) (rho : Real) (hrho : rho < -1)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity f rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → f y ≤ f x)
    (hMeas : Measurable f) :
    (Tendsto (fun x : Real => (∫ y in Ioi x, f y) / (x * f x)) atTop
      (nhds (-1 / (rho + 1)))) ∧
    Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => ∫ y in Ioi x, f y) (rho + 1) := by sorry
