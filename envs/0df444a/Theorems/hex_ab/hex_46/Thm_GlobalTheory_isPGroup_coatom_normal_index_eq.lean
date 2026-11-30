-- Prove2me | Theorems.hex_ab.hex_46.Thm_GlobalTheory_isPGroup_coatom_normal_index_eq
-- name    : GlobalTheory.isPGroup_coatom_normal_index_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:05.056859+00:00
-- url     : https://prove2.me/theorems/ab46ff0d-157a-4b82-8b8e-23a5f0d0183a
-- title:
--   Global Theory: is PGroup coatom normal index eq
-- statement:
--   The Global Theory construction uses the is PGroup coatom normal index eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubringGaloisStableOfKummer.lean#L9-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubringGaloisStableOfKummer.lean#L9-L51

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjValuationSubringSameTraceStatement
import Definitions.hex_f8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory

theorem GlobalTheory.isPGroup_coatom_normal_index_eq {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P]
    [Finite P] (hP : IsPGroup p P) (K : Subgroup P) (hK : IsCoatom K) :
    K.Normal ∧ K.index = p := by sorry
