-- Prove2me | Theorems.hex_8b.hex_eb.Thm_GlobalTheory_PhiGam_PolarKernel_finrank_quot
-- name    : GlobalTheory.PhiGam.PolarKernel.finrank_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:11.138794+00:00
-- url     : https://prove2.me/theorems/8beb1199-cbf2-51fe-9710-1d1719edce00
-- title:
--   Polar Kernel: finrank quot
-- statement:
--   The Polar Kernel construction uses the finrank quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaMinusOneDivVariablePolarKernelLeSenWeights.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaMinusOneDivVariablePolarKernelLeSenWeights.lean#L13-L17

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_c7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaMinusOneDivVariablePolarKernelLeSenWeights
import Theorems.hex_6f.hex_15.Thm_GlobalTheory_PhiGam_GmultAdd_finrank_quot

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

theorem GlobalTheory.PhiGam.PolarKernel.finrank_quot (A B : Submodule k U) :
    finrank k (↥A ⧸ B.submoduleOf A) = finrank k (A.map B.mkQ) := by sorry
