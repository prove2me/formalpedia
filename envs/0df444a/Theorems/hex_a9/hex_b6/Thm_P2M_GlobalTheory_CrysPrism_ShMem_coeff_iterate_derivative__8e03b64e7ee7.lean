-- Prove2me | Theorems.hex_a9.hex_b6.Thm_P2M_GlobalTheory_CrysPrism_ShMem_coeff_iterate_derivative__8e03b64e7ee7
-- name    : P2M_GlobalTheory_CrysPrism_ShMem_coeff_iterate_derivative__8e03b64e7ee7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:21.776326+00:00
-- url     : https://prove2.me/theorems/a9b652ec-f051-5a80-9b3a-e4e8ef337b0a
-- title:
--   P2 M Global Theory Crys Prism Sh Mem coeff iterate derivative  8e03b64e7ee7: P2 M Global Theory Crys Prism Sh Mem coeff iterate derivative  8e03b64e7ee7
-- statement:
--   The P2 M Global Theory Crys Prism Sh Mem coeff iterate derivative  8e03b64e7ee7 construction uses the P2 M Global Theory Crys Prism Sh Mem coeff iterate derivative  8e03b64e7ee7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorShiftFrobeniusMemDividedTwoVariableGenerat.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TaylorShiftFrobeniusMemDividedTwoVariableGenerat.lean#L9-L16

import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGenerat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.ShMem

theorem P2M_GlobalTheory_CrysPrism_ShMem_coeff_iterate_derivative__8e03b64e7ee7 {R : Type} [CommRing R] (f : R⟦X⟧) (i n : ℕ) :
    coeff n ((PowerSeries.derivative R)^[i] f) = ((n + i).descFactorial i : R) * coeff (n + i) f := by sorry

alias «GlobalTheory».«CrysPrism».«ShMem».«coeff_iterate_derivative'» := P2M_GlobalTheory_CrysPrism_ShMem_coeff_iterate_derivative__8e03b64e7ee7
