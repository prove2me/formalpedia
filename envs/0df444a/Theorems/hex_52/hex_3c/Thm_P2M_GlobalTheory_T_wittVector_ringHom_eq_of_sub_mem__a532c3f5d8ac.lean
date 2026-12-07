-- Prove2me | Theorems.hex_52.hex_3c.Thm_P2M_GlobalTheory_T_wittVector_ringHom_eq_of_sub_mem__a532c3f5d8ac
-- name    : P2M_GlobalTheory_T_wittVector_ringHom_eq_of_sub_mem__a532c3f5d8ac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:17:10.905368+00:00
-- url     : https://prove2.me/theorems/523c3029-487d-5e45-b9ba-120840753fbe
-- title:
--   P2 M Global Theory T witt Vector ring Hom eq of sub mem  a532c3f5d8ac: P2 M Global Theory T witt Vector ring Hom eq of sub mem  a532c3f5d8ac
-- statement:
--   The P2 M Global Theory T witt Vector ring Hom eq of sub mem  a532c3f5d8ac construction uses the P2 M Global Theory T witt Vector ring Hom eq of sub mem  a532c3f5d8ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittVectorRingHomEqOfSubMemStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WittVectorRingHomEqOfSubMemStatement.lean#L8-L9

import Mathlib
import Definitions.hex_55.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorRingHomEqOfSubMem
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorRingHomEqOfSubMemStatement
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

theorem P2M_GlobalTheory_T_wittVector_ringHom_eq_of_sub_mem__a532c3f5d8ac : ∀ (l : ℕ) [Fact l.Prime] (k : Type) [CommRing k] [CharP k l] [PerfectRing k l] (C : Type) [CommRing C] (J : Ideal C), (l : C) ∈ J → IsHausdorff J C → ∀ ω ω' : WittVector l k →+* C, (∀ w, ω w - ω' w ∈ J) → ω = ω' := by sorry

alias «GlobalTheory».«T».«wittVector_ringHom_eq_of_sub_mem'» := P2M_GlobalTheory_T_wittVector_ringHom_eq_of_sub_mem__a532c3f5d8ac
