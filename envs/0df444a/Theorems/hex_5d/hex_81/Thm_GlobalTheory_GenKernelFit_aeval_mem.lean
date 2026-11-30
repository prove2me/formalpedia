-- Prove2me | Theorems.hex_5d.hex_81.Thm_GlobalTheory_GenKernelFit_aeval_mem
-- name    : GlobalTheory.GenKernelFit.aeval_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:20.866799+00:00
-- url     : https://prove2.me/theorems/5d81e017-23d2-4902-b86f-6f6694734d8f
-- title:
--   Gen Kernel Fit: aeval mem
-- statement:
--   The Gen Kernel Fit construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaNablaMemOfKillingPolynomial.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaNablaMemOfKillingPolynomial.lean#L11-L19

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaConditionShiftAndDivVariableMem
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisBis
import Definitions.hex_b6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaNablaMemOfKillingPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.GenKernelFit

theorem GlobalTheory.GenKernelFit.aeval_mem {k U : Type} [Field k] [AddCommGroup U] [Module k U] (T : Module.End k U) (Q : Submodule k U)
    (hQ : ∀ y ∈ Q, T y ∈ Q) (p : Polynomial k) : ∀ y ∈ Q, Polynomial.aeval T p y ∈ Q := by sorry
