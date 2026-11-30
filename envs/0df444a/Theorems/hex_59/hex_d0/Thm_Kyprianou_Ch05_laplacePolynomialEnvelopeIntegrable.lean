-- Prove2me | Theorems.hex_59.hex_d0.Thm_Kyprianou_Ch05_laplacePolynomialEnvelopeIntegrable
-- name    : Kyprianou.Ch05.laplacePolynomialEnvelopeIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:43:53.692586+00:00
-- url     : https://prove2.me/theorems/59d0178b-4a30-5b30-90c8-0c304e95da03
-- title:
--   Exponential times a positive power is integrable on the positive ray
-- statement:
--   Exponential times a positive power is integrable on the positive ray
-- source:
--   Kyprianou (2006), Theorems 5.13–5.14, Abelian direction.

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.laplacePolynomialEnvelopeIntegrable
    (p : Real) (hp : 0 ≤ p) :
    IntegrableOn (fun y : Real => Real.exp (-y)*(1+(2*y)^p)) (Ioi 0) := by sorry
