-- Prove2me | Theorems.hex_91.hex_55.Thm_GlobalTheory_JSW_KerDeriv_eventually_inv_bdd
-- name    : GlobalTheory.JSW.KerDeriv.eventually_inv_bdd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:45:30.413017+00:00
-- url     : https://prove2.me/theorems/91556f14-add5-5209-b366-71439c8e44f1
-- title:
--   Ker Deriv: eventually inv bdd
-- statement:
--   The Ker Deriv construction uses the eventually inv bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasFDerivAtRealLieChartKernelOperatorAtOne.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasFDerivAtRealLieChartKernelOperatorAtOne.lean#L32-L42

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_ef.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormFderivChartLeOfBoundedLieDerivativesStatement
import Definitions.hex_8d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealLieChartKernelOperatorAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW Topology
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KerDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.JSW.KerDeriv.eventually_inv_bdd :
    ∀ᶠ Y in 𝓝 (oneL E a), Y ∈ invSet E a ∧ ‖toL (Matrix.of Y)⁻¹‖ < ‖oneL E a‖ + 1 := by sorry
