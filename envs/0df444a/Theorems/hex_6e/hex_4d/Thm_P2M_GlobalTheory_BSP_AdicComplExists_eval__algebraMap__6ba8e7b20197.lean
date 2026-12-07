-- Prove2me | Theorems.hex_6e.hex_4d.Thm_P2M_GlobalTheory_BSP_AdicComplExists_eval__algebraMap__6ba8e7b20197
-- name    : P2M_GlobalTheory_BSP_AdicComplExists_eval__algebraMap__6ba8e7b20197
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:14.480581+00:00
-- url     : https://prove2.me/theorems/6e4dd52f-ec06-56e3-a429-02493a942be0
-- title:
--   P2 M Global Theory BSP Adic Compl Exists eval  algebra Map  6ba8e7b20197: P2 M Global Theory BSP Adic Compl Exists eval  algebra Map  6ba8e7b20197
-- statement:
--   The P2 M Global Theory BSP Adic Compl Exists eval  algebra Map  6ba8e7b20197 construction uses the P2 M Global Theory BSP Adic Compl Exists eval  algebra Map  6ba8e7b20197 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsAdicCompletionMapOfFg.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsAdicCompletionMapOfFg.lean#L11-L13

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_6e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsAdicCompletionMapOfFg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.AdicComplExists
variable {L : Type} [CommRing L] {J : Ideal L}

theorem P2M_GlobalTheory_BSP_AdicComplExists_eval__algebraMap__6ba8e7b20197 (n : ℕ) (r : L) :
    AdicCompletion.evalₐ J n (algebraMap L (AdicCompletion J L) r) = Ideal.Quotient.mk _ r := by sorry

alias «GlobalTheory».«BSP».«AdicComplExists».«evalₐ_algebraMap'» := P2M_GlobalTheory_BSP_AdicComplExists_eval__algebraMap__6ba8e7b20197
