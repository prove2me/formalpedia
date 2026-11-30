-- Prove2me | Theorems.hex_58.hex_df.Thm_P2M_GlobalTheory_GLm_ParCoset_card_lt__a79d36ce4a9e
-- name    : P2M_GlobalTheory_GLm_ParCoset_card_lt__a79d36ce4a9e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:09:03.367226+00:00
-- url     : https://prove2.me/theorems/58df993f-ace2-537c-867a-7a96743d4c77
-- title:
--   P2 M Global Theory GLm Par Coset card lt  a79d36ce4a9e: P2 M Global Theory GLm Par Coset card lt  a79d36ce4a9e
-- statement:
--   The P2 M Global Theory GLm Par Coset card lt  a79d36ce4a9e construction uses the P2 M Global Theory GLm Par Coset card lt  a79d36ce4a9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShuffle.lean#L128-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsShuffle.lean#L128-L130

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

theorem P2M_GlobalTheory_GLm_ParCoset_card_lt__a79d36ce4a9e {a : ℕ} (ha : a ≤ n) : #{j : Fin n | (j : ℕ) < a} = a := by sorry

alias «GlobalTheory».«GLm».«ParCoset».«card_lt'» := P2M_GlobalTheory_GLm_ParCoset_card_lt__a79d36ce4a9e
