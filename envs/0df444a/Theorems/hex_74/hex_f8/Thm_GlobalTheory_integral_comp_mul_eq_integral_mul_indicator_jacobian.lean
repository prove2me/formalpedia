-- Prove2me | Theorems.hex_74.hex_f8.Thm_GlobalTheory_integral_comp_mul_eq_integral_mul_indicator_jacobian
-- name    : GlobalTheory.integral_comp_mul_eq_integral_mul_indicator_jacobian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:42:58.932667+00:00
-- url     : https://prove2.me/theorems/74f8079b-1a2e-5bfc-bc94-bbe393abc74c
-- title:
--   Global Theory: integral comp mul eq integral mul indicator jacobian
-- statement:
--   The Global Theory construction uses the integral comp mul eq integral mul indicator jacobian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChangeOfVariablesInjectiveIndicator.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChangeOfVariablesInjectiveIndicator.lean#L8-L32

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_8c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChangeOfVariablesInjectiveIndicator
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.integral_comp_mul_eq_integral_mul_indicator_jacobian
    (d : ℕ) (g h : (Fin d → ℂ) → Fin d → ℂ) (g' : (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (s : Set (Fin d → ℂ)) (F φ K : (Fin d → ℂ) → ℝ)
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x) (hinj : Set.InjOn g s)
    (hhg : ∀ x ∈ s, h (g x) = x) (hdet : ∀ x ∈ s, (g' x).det ≠ 0) (hF : ∀ x, x ∉ s → F x = 0)
    (hK : K = (g '' s).indicator (fun w => F (h w) * |(g' (h w)).det|⁻¹)) :
    ∫ x, φ (g x) * F x = ∫ w, φ w * K w := by sorry
