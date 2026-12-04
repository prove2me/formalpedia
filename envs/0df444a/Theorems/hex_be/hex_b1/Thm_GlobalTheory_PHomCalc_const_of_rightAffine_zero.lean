-- Prove2me | Theorems.hex_be.hex_b1.Thm_GlobalTheory_PHomCalc_const_of_rightAffine_zero
-- name    : GlobalTheory.PHomCalc.const_of_rightAffine_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:31.345583+00:00
-- url     : https://prove2.me/theorems/beb10649-9b22-58b3-aa7b-ac795ca87e19
-- title:
--   PHom Calc: const of right Affine zero
-- statement:
--   The PHom Calc construction uses the const of right Affine zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L110-L116

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PHomCalc

theorem GlobalTheory.PHomCalc.const_of_rightAffine_zero {H : ℝ → ℝ} (hc : ContinuousOn H (Set.Ioc 0 1))
    (hd : ∀ r ∈ Set.Ioo (0:ℝ) 1, RightAffine H r 0) : ∀ x ∈ Set.Ioc (0:ℝ) 1, H x = H 1 := by sorry
