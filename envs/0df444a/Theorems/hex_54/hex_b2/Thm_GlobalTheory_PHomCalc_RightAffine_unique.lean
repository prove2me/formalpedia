-- Prove2me | Theorems.hex_54.hex_b2.Thm_GlobalTheory_PHomCalc_RightAffine_unique
-- name    : GlobalTheory.PHomCalc.RightAffine.unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:26.874481+00:00
-- url     : https://prove2.me/theorems/54b27158-2664-52e1-b9b9-921e5f9025e5
-- title:
--   Right Affine: unique
-- statement:
--   The Right Affine construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L11-L22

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

theorem GlobalTheory.PHomCalc.RightAffine.unique {f : ℝ → ℝ} {r k k' : ℝ} (h : RightAffine f r k)
    (h' : RightAffine f r k') : k = k' := by sorry
