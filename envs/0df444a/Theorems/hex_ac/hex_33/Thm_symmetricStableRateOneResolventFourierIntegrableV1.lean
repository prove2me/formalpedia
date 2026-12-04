-- Prove2me | Theorems.hex_ac.hex_33.Thm_symmetricStableRateOneResolventFourierIntegrableV1
-- name    : symmetricStableRateOneResolventFourierIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:32:21.844849+00:00
-- url     : https://prove2.me/theorems/ac33cc7a-7828-56bf-b031-897cfc62a639
-- title:
--   Fourier integrability for the symmetric stable rate-one resolvent
-- statement:
--   For an exponent alpha larger than one and scale c positive, the real part of the symmetric stable rate-one resolvent reciprocal is Lebesgue integrable.
-- source:
--   Kyprianou (2006), Chapters 3 and 7, proof of point hitting and the resolvent test.

import Mathlib
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem symmetricStableRateOneResolventFourierIntegrableV1
    (α c : ℝ) (hα : 1 < α) (hc : 0 < c) :
    Integrable (fun θ : ℝ => ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re) volume := by sorry
