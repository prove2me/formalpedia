-- Prove2me | Theorems.hex_d0.hex_05.Thm_GlobalTheory_LipschitzTR_norm_pow_mul_cexp_neg
-- name    : GlobalTheory.LipschitzTR.norm_pow_mul_cexp_neg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:09:02.749801+00:00
-- url     : https://prove2.me/theorems/d0053d51-bc03-4c6c-9e0a-809de14a20e8
-- title:
--   Lipschitz TR: norm pow mul cexp neg
-- statement:
--   The Lipschitz TR construction uses the norm pow mul cexp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierLipschitzOneVariableKernelEq.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierLipschitzOneVariableKernelEq.lean#L12-L17

import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
import Definitions.hex_07.hex_46.Def_Formalism_LatticeTheta_Statement
import Definitions.hex_b1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierLipschitzOneVariableKernelEq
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
open Set Filter Topology

theorem GlobalTheory.LipschitzTR.norm_pow_mul_cexp_neg (n : ℕ) (r : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ n * Complex.exp (-(r * t))‖ = t ^ (n : ℝ) * Real.exp (-r.re * t ^ (1 : ℝ)) := by sorry
