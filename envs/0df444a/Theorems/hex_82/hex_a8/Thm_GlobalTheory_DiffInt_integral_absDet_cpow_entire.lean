-- Prove2me | Theorems.hex_82.hex_a8.Thm_GlobalTheory_DiffInt_integral_absDet_cpow_entire
-- name    : GlobalTheory.DiffInt.integral_absDet_cpow_entire
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:38:11.945762+00:00
-- url     : https://prove2.me/theorems/82a8294b-ee78-59d0-a7b2-1087e26fe5d2
-- title:
--   Diff Int: integral abs Det cpow entire
-- statement:
--   The Diff Int construction uses the integral abs Det cpow entire property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralAbsDetCpowBoundedShellEntire.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralAbsDetCpowBoundedShellEntire.lean#L17-L41

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_05.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormRsHatLeConst
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralUpperMspan
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousIntegralOfCompact
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralRsHatZero
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinIntegralRapidDecayEntireOfLeOne
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralAbsDetCpowBoundedShellEntire
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped nonZeroDivisors ComplexConjugate
open GlobalTheory GlobalTheory.DiffInt

theorem GlobalTheory.DiffInt.integral_absDet_cpow_entire : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (μ : Measure (GA E a)) (S : Set (GA E a)), NullMeasurableSet S μ → μ S < ⊤ → ∀ c : ℝ, 0 < c → (∀ g ∈ S, c ≤ (ideleModule E (GeneralLinearGroup.det g) : ℝ) ∧ (ideleModule E (GeneralLinearGroup.det g) : ℝ) ≤ 1) → ∀ F : GA E a → ℂ, Continuous F → ∀ C : ℝ, (∀ g, ‖F g‖ ≤ C) → Differentiable ℂ fun s : ℂ => ∫ g in S, F g * ((ideleModule E (GeneralLinearGroup.det g) : ℝ) : ℂ) ^ (s - 1) ∂μ := by sorry
