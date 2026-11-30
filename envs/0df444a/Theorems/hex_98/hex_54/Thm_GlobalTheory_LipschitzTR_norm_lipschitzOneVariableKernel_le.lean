-- Prove2me | Theorems.hex_98.hex_54.Thm_GlobalTheory_LipschitzTR_norm_lipschitzOneVariableKernel_le
-- name    : GlobalTheory.LipschitzTR.norm_lipschitzOneVariableKernel_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T18:12:16.046845+00:00
-- url     : https://prove2.me/theorems/9854cd40-29c1-455d-a16c-5e4f551c6a8f
-- title:
--   Lipschitz TR: norm lipschitz One Variable Kernel le
-- statement:
--   The Lipschitz TR construction uses the norm lipschitz One Variable Kernel le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIsBigORpowLipschitzProductKernel.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIsBigORpowLipschitzProductKernel.lean#L24-L36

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

theorem GlobalTheory.LipschitzTR.norm_lipschitzOneVariableKernel_le (k : ℕ) (w : ℂ) (t : ℝ) :
    ‖phi1 k w t‖ ≤ |t| ^ (k - 1) * Real.exp (-(2 * Real.pi * |w.im|) * |t|) := by sorry
