-- Prove2me | Theorems.hex_5f.hex_05.Thm_P2M_GlobalTheory_GLm_ParCoset_card_split__208bfd731687
-- name    : P2M_GlobalTheory_GLm_ParCoset_card_split__208bfd731687
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:05.915393+00:00
-- url     : https://prove2.me/theorems/5f05b8b8-84b0-4cb4-9f59-0a82b9a6a426
-- title:
--   P2 M Global Theory GLm Par Coset card split  208bfd731687: P2 M Global Theory GLm Par Coset card split  208bfd731687
-- statement:
--   The P2 M Global Theory GLm Par Coset card split  208bfd731687 construction uses the P2 M Global Theory GLm Par Coset card split  208bfd731687 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShuffle.lean#L136-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShuffle.lean#L136-L139

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_bf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShuffle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParCoset
open GlobalTheory.FinGL Formalism.L2.DIV Finset
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem P2M_GlobalTheory_GLm_ParCoset_card_split__208bfd731687 (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    #{j : Fin n | P j ∧ Q j} + #{j : Fin n | ¬ P j ∧ Q j} = #{j : Fin n | Q j} := by sorry

alias «GlobalTheory».«GLm».«ParCoset».«card_split'» := P2M_GlobalTheory_GLm_ParCoset_card_split__208bfd731687
