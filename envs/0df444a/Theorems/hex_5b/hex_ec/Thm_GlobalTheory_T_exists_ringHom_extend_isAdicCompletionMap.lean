-- Prove2me | Theorems.hex_5b.hex_ec.Thm_GlobalTheory_T_exists_ringHom_extend_isAdicCompletionMap
-- name    : GlobalTheory.T.exists_ringHom_extend_isAdicCompletionMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:15:01.85363+00:00
-- url     : https://prove2.me/theorems/5bece5e4-4099-5c7b-b2e0-e15b2a36322f
-- title:
--   T: exists ring Hom extend is Adic Completion Map
-- statement:
--   The T construction uses the exists ring Hom extend is Adic Completion Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRingHomExtendIsAdicCompletionMapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRingHomExtendIsAdicCompletionMapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingHomExtendIsAdicCompletionMap
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_58.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingHomExtendIsAdicCompletionMapStatement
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

theorem GlobalTheory.T.exists_ringHom_extend_isAdicCompletionMap : ∀ (L : Type) [CommRing L] (Q : Type) [CommRing Q] (C : Type) [CommRing C] (i : L →+* Q) (J : Ideal L) (JC : Ideal C), IsCompl i J → IsAdicComplete JC C → ∀ g : L →+* C, J.map g ≤ JC → ∃ h : Q →+* C, h.comp i = g := by sorry
