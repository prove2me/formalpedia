-- Prove2me | Theorems.hex_64.hex_86.Thm_GlobalTheory_PHomCalc_RightAffine_anti_of_concave
-- name    : GlobalTheory.PHomCalc.RightAffine.anti_of_concave
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:18:53.812669+00:00
-- url     : https://prove2.me/theorems/6486f1b4-3ef2-5f81-a6c2-23dfdce7e56b
-- title:
--   Right Affine: anti of concave
-- statement:
--   The Right Affine construction uses the anti of concave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L78-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L78-L108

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

theorem GlobalTheory.PHomCalc.RightAffine.anti_of_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioc 0 1) f)
    {r t k k' : ℝ} (hr : 0 < r) (hrt : r < t) (ht1 : t < 1) (hk : RightAffine f r k)
    (hk' : RightAffine f t k') : k' ≤ k := by sorry
