-- Prove2me | Theorems.hex_64.hex_02.Thm_Kyprianou_Ch05_bivariateLevyMeasureSigmaFiniteV1
-- name    : Kyprianou.Ch05.bivariateLevyMeasureSigmaFiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:24.176851+00:00
-- url     : https://prove2.me/theorems/640268a3-ecc3-4372-9192-a1ae3a3bc3f3
-- title:
--   Sigma-finiteness of a bivariate subordinator jump measure
-- statement:
--   The quadrant-supported jump measure with no atom at the zero vector and finite integral of min(1,z1+z2) is sigma finite.
-- source:
--   Kyprianou (2006), Exercise 5.4, bivariate Lévy measure.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateLevyMeasureSigmaFiniteV1
    (Pi : Measure (Real × Real))
    (hSupport : Pi ((Ici (0 : Real)).prod (Ici (0 : Real)))ᶜ = 0)
    (hZero : Pi {((0 : Real), (0 : Real))} = 0)
    (hInt : (∫⁻ z : Real × Real,
      ENNReal.ofReal (min (1 : Real) (z.1 + z.2)) ∂Pi) < ⊤) :
    SigmaFinite Pi := by sorry
