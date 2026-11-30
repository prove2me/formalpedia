-- Prove2me | Theorems.hex_59.hex_fb.Thm_GlobalTheory_LipschitzTR_continuous_and_isBigO_rpow_Phi
-- name    : GlobalTheory.LipschitzTR.continuous_and_isBigO_rpow_Phi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T18:10:50.942538+00:00
-- url     : https://prove2.me/theorems/59fbda8c-28da-4871-ad2d-d00fd1fede27
-- title:
--   Lipschitz TR: continuous and is Big O rpow Phi
-- statement:
--   The Lipschitz TR construction uses the continuous and is Big O rpow Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIsBigORpowLipschitzProductKernel.lean#L83-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIsBigORpowLipschitzProductKernel.lean#L83-L122

import Mathlib
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
import Definitions.hex_07.hex_46.Def_Formalism_LatticeTheta_Statement
import Definitions.hex_50.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIsBigORpowLipschitzProductKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField nonZeroDivisors MeasureTheory GlobalTheory.LipschitzTR GlobalTheory.IndefiniteRowSideFullHecke.TraceDualDifferent
open scoped FourierTransform RealInnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LipschitzTR

theorem GlobalTheory.LipschitzTR.continuous_and_isBigO_rpow_Phi (F : Type) [Field F] [NumberField F] (k : ℕ) (hk : 2 ≤ k)
    (z : (F →+* ℝ) → ℂ) (hz : ∀ τ, (z τ).im ≠ 0) :
    Continuous (Phi k z) ∧ ∀ b : ℝ, Phi k z =O[Filter.cocompact (RSp F)] fun v => ‖v‖ ^ (-b) := by sorry
