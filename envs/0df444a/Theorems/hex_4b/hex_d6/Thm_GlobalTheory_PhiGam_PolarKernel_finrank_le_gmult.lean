-- Prove2me | Theorems.hex_4b.hex_d6.Thm_GlobalTheory_PhiGam_PolarKernel_finrank_le_gmult
-- name    : GlobalTheory.PhiGam.PolarKernel.finrank_le_gmult
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:51.090843+00:00
-- url     : https://prove2.me/theorems/4bd6ef93-ffbd-4872-8f08-28c252c4f912
-- title:
--   Polar Kernel: finrank le gmult
-- statement:
--   The Polar Kernel construction uses the finrank le gmult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaMinusOneDivVariablePolarKernelLeSenWeights.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaMinusOneDivVariablePolarKernelLeSenWeights.lean#L19-L32

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaMinusOneDivVariablePolarKernelLeSenWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarKernel
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {U : Type} [AddCommGroup U] [Module k U]

theorem GlobalTheory.PhiGam.PolarKernel.finrank_le_gmult (T : Module.End k U) (P Q Z S : Submodule k U) [FiniteDimensional k S]
    (hP : P ≤ S ⊔ Q) (hZ : ∀ x ∈ Z, x ∈ P ∧ T x ∈ Q) :
    finrank k (↥Z ⧸ Q.submoduleOf Z) ≤ gmult T P Q 0 := by sorry
