-- Prove2me | Theorems.hex_59.hex_15.Thm_GroundTheory_Global_complexGaussian_natCast
-- name    : GroundTheory.Global.complexGaussian_natCast
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:56:15.015954+00:00
-- url     : https://prove2.me/theorems/591537c7-e811-4da7-a227-f9dedbeaa1fc
-- title:
--   Global: complex Gaussian nat Cast
-- statement:
--   The Global construction uses the complex Gaussian nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GaussianComplexFourier.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GaussianComplexFourier.lean#L75-L78

import Mathlib
import Definitions.hex_2c.hex_61.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplex
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Complex MeasureTheory Set Real ComplexConjugate
open scoped FourierTransform
noncomputable section

theorem GroundTheory.Global.complexGaussian_natCast (n : ℕ) :
    complexGaussian n = fun z ↦ z ^ n * Complex.exp (-2 * π * (‖z‖ : ℂ) ^ 2) := by sorry
