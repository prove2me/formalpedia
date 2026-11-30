-- Prove2me | Theorems.hex_c9.hex_2e.Thm_GlobalTheory_HermFrame_posDef_gradedGram
-- name    : GlobalTheory.HermFrame.posDef_gradedGram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:07:17.726966+00:00
-- url     : https://prove2.me/theorems/c92e3ff1-d9ba-5637-a0b8-c0a7ad1d35a5
-- title:
--   Herm Frame: pos Def graded Gram
-- statement:
--   The Herm Frame construction uses the pos Def graded Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LeTwoMulOfForallScale.lean#L485-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LeTwoMulOfForallScale.lean#L485-L492

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate
open scoped ComplexOrder MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.HermFrame
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
variable {N : ℕ}

theorem GlobalTheory.HermFrame.posDef_gradedGram {H : Matrix (Fin N) (Fin N) ℂ} (h : H.PosDef) (i : Fin N) :
    (gradedGram H i).PosDef := by sorry
