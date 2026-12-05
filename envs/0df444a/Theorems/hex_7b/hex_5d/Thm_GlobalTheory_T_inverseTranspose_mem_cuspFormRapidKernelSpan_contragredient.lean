-- Prove2me | Theorems.hex_7b.hex_5d.Thm_GlobalTheory_T_inverseTranspose_mem_cuspFormRapidKernelSpan_contragredient
-- name    : GlobalTheory.T.inverseTranspose_mem_cuspFormRapidKernelSpan_contragredient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T21:07:24.478494+00:00
-- url     : https://prove2.me/theorems/7b5d5f40-ea8c-5ee9-9862-cd5e7b8f1baa
-- title:
--   T: inverse Transpose mem cusp Form Rapid Kernel Span contragredient
-- statement:
--   The T construction uses the inverse Transpose mem cusp Form Rapid Kernel Span contragredient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InverseTransposeMemCuspFormRapidKernelSpanContraStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InverseTransposeMemCuspFormRapidKernelSpanContraStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InverseTransposeMemCuspFormRapidKernelSpanContra
import Mathlib
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_1e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InverseTransposeMemCuspFormRapidKernelSpanContraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Global.IdeleGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inverseTranspose_mem_cuspFormRapidKernelSpan_contragredient : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (F : GA E a → ℂ), F ∈ GlobalTheory.JSW.mspanR π → (fun g => F (invT a (Ad E) g)) ∈ GlobalTheory.JSW.mspanR π.contra := by sorry
