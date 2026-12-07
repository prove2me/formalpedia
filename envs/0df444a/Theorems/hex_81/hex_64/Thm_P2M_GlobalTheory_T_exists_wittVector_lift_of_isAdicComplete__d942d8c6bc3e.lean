-- Prove2me | Theorems.hex_81.hex_64.Thm_P2M_GlobalTheory_T_exists_wittVector_lift_of_isAdicComplete__d942d8c6bc3e
-- name    : P2M_GlobalTheory_T_exists_wittVector_lift_of_isAdicComplete__d942d8c6bc3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:58.38077+00:00
-- url     : https://prove2.me/theorems/81647052-668d-5511-8e20-b7c6443626f6
-- title:
--   P2 M Global Theory T exists witt Vector lift of is Adic Complete  d942d8c6bc3e: P2 M Global Theory T exists witt Vector lift of is Adic Complete  d942d8c6bc3e
-- statement:
--   The P2 M Global Theory T exists witt Vector lift of is Adic Complete  d942d8c6bc3e construction uses the P2 M Global Theory T exists witt Vector lift of is Adic Complete  d942d8c6bc3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWittVectorLiftOfIsAdicCompleteStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWittVectorLiftOfIsAdicCompleteStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorLiftOfIsAdicComplete
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittVectorLiftOfIsAdicCompleteStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_wittVector_lift_of_isAdicComplete__d942d8c6bc3e : ∀ (l : ℕ) [Fact l.Prime] (k : Type) [CommRing k] [CharP k l] [PerfectRing k l] (C : Type) [CommRing C] (J : Ideal C), (l : C) ∈ J → IsAdicComplete J C → ∀ ψ : k →+* C ⧸ J, ∃ ω : WittVector l k →+* C, ∀ w, Ideal.Quotient.mk J (ω w) = ψ (w.coeff 0) := by sorry

alias «GlobalTheory».«T».«exists_wittVector_lift_of_isAdicComplete'» := P2M_GlobalTheory_T_exists_wittVector_lift_of_isAdicComplete__d942d8c6bc3e
