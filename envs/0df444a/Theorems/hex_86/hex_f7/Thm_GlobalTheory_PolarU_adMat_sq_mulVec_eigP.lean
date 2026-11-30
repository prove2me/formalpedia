-- Prove2me | Theorems.hex_86.hex_f7.Thm_GlobalTheory_PolarU_adMat_sq_mulVec_eigP
-- name    : GlobalTheory.PolarU.adMat_sq_mulVec_eigP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:13:45.900056+00:00
-- url     : https://prove2.me/theorems/86f76820-0d00-4ba0-9e73-364ad4a7dbef
-- title:
--   Polar U: ad Mat sq mul Vec eig P
-- statement:
--   The Polar U construction uses the ad Mat sq mul Vec eig P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdMatSqMulVecAdSqEigenvectorMatrixUnitP.lean#L91-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdMatSqMulVecAdSqEigenvectorMatrixUnitP.lean#L91-L103

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_ee.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdMatSqMulVecAdSqEigenvectorMatrixUnitP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PolarU
variable {p q : ℕ}

theorem GlobalTheory.PolarU.adMat_sq_mulVec_eigP (p q : ℕ) (h : ℕ → ℝ) (ab : PIx p q) :
    (adMat (aOf p q h) ^ 2) *ᵥ eigP ab.1 = (((rootP h ab.1 : ℝ) : ℂ) ^ 2) • eigP ab.1 := by sorry
