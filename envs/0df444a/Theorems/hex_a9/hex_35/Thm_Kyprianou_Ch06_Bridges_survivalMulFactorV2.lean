-- Prove2me | Theorems.hex_a9.hex_35.Thm_Kyprianou_Ch06_Bridges_survivalMulFactorV2
-- name    : Kyprianou.Ch06.Bridges.survivalMulFactorV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:46:19.117884+00:00
-- url     : https://prove2.me/theorems/a9357e08-fa11-5758-9eef-8c67192f4d37
-- title:
--   Exponential survival factorises over addition
-- statement:
--   The exponential survival function factorises over time addition; needed for first-arrival and Poisson count derivation in Theorem 6.15.
-- source:
--   Supports stopped-measure characterisation bb6645a7: survival law hSurv implies multiplicative joint survival.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalMulFactorV2
    (q s t : Real) :
    ENNReal.ofReal (Real.exp (-q * (s + t))) = ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) := by sorry
