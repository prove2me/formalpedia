-- Prove2me | Theorems.hex_8a.hex_24.Thm_GlobalTheory_JSW_WhitCont_continuous_whit
-- name    : GlobalTheory.JSW.WhitCont.continuous_whit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:45:55.959269+00:00
-- url     : https://prove2.me/theorems/8a24a714-feb7-50b5-8fc1-a5a06fb3ae48
-- title:
--   Whit Cont: continuous whit
-- statement:
--   The Whit Cont construction uses the continuous whit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGlobalWhittakerCoefficientGLAdeles.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGlobalWhittakerCoefficientGLAdeles.lean#L12-L32

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_95.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGlobalWhittakerCoefficientGLAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep
open scoped ENNReal ComplexConjugate nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.WhitCont
open GroundTheory.Automorphic.FourierWhittaker

theorem GlobalTheory.JSW.WhitCont.continuous_whit : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (F : GA E a → ℂ), Continuous F →
    (∃ C : ℝ, ∀ g, ‖F g‖ ≤ C) → Continuous (GlobalTheory.JSW.whit F) := by sorry
