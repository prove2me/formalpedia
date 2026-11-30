-- Prove2me | Theorems.hex_64.hex_c2.Thm_GlobalTheory_LogNormPluriharm_fderiv_fderiv_log_normSq_I_symm
-- name    : GlobalTheory.LogNormPluriharm.fderiv_fderiv_log_normSq_I_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:47:18.69305+00:00
-- url     : https://prove2.me/theorems/64c2b94c-b2ae-5e29-b4f6-cd68042f0337
-- title:
--   Log Norm Pluriharm: fderiv fderiv log norm Sq I symm
-- statement:
--   The Log Norm Pluriharm construction uses the fderiv fderiv log norm Sq I symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSqHolomorphicDdcZero.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormSqHolomorphicDdcZero.lean#L9-L44

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.LogNormPluriharm

theorem GlobalTheory.LogNormPluriharm.fderiv_fderiv_log_normSq_I_symm {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {U : Set V} {φ : V → ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U)
    (h0 : ∀ P ∈ U, φ P ≠ 0) {P : V} (hP : P ∈ U) (v w : V) :
    fderiv ℝ (fun Q => fderiv ℝ (fun Q => Real.log (‖φ Q‖ ^ 2)) Q (Complex.I • v)) P w =
    fderiv ℝ (fun Q => fderiv ℝ (fun Q => Real.log (‖φ Q‖ ^ 2)) Q (Complex.I • w)) P v := by sorry
