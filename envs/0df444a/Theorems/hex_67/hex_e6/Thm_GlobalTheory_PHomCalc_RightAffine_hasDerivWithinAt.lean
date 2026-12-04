-- Prove2me | Theorems.hex_67.hex_e6.Thm_GlobalTheory_PHomCalc_RightAffine_hasDerivWithinAt
-- name    : GlobalTheory.PHomCalc.RightAffine.hasDerivWithinAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:02.740479+00:00
-- url     : https://prove2.me/theorems/67e6f4a0-9795-5aff-8366-3fa54b834166
-- title:
--   Right Affine: has Deriv Within At
-- statement:
--   The Right Affine construction uses the has Deriv Within At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean#L67-L76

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

theorem GlobalTheory.PHomCalc.RightAffine.hasDerivWithinAt {f : ℝ → ℝ} {r k : ℝ} (h : RightAffine f r k) :
    HasDerivWithinAt f k (Set.Ici r) r := by sorry
