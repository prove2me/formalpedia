-- Prove2me | Theorems.hex_aa.hex_74.Thm_Formalism_FourierDecayAlt_P5_HerB_int_dZ_mul
-- name    : Formalism.FourierDecayAlt.P5.HerB.int_dZ_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:50:45.732237+00:00
-- url     : https://prove2.me/theorems/aa74f619-369c-5730-8122-95215b6ad14d
-- title:
--   Her B: int d Z mul
-- statement:
--   The Her B construction uses the int d Z mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L40-L57

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerB.int_dZ_mul (f G : ℂ → ℂ)
    (hf : ∀ x ∈ tsupport G, DifferentiableAt ℝ f x) (hG : ∀ x ∈ tsupport f, DifferentiableAt ℝ G x)
    (h1 : Integrable (fun x => fderiv ℝ f x 1 * G x)) (h2 : Integrable (fun x => f x * fderiv ℝ G x 1))
    (h3 : Integrable (fun x => fderiv ℝ f x Complex.I * G x))
    (h4 : Integrable (fun x => f x * fderiv ℝ G x Complex.I)) (h5 : Integrable (fun x => f x * G x)) :
    ∫ x, NF.dZ f x * G x = -∫ x, f x * NF.dZ G x := by sorry
