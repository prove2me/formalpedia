-- Prove2me | Theorems.hex_49.hex_f0.Thm_P2M_GlobalTheory_TranslNatural_per_add__a3e81ab67d80
-- name    : P2M_GlobalTheory_TranslNatural_per_add__a3e81ab67d80
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:59:58.768783+00:00
-- url     : https://prove2.me/theorems/49f05fa5-ec85-4d99-810d-065542cb8ea5
-- title:
--   P2 M Global Theory Transl Natural per add  a3e81ab67d80: P2 M Global Theory Transl Natural per add  a3e81ab67d80
-- statement:
--   The P2 M Global Theory Transl Natural per add  a3e81ab67d80 construction uses the P2 M Global Theory Transl Natural per add  a3e81ab67d80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnCompPeriodTranslation.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnCompPeriodTranslation.lean#L15-L19

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem P2M_GlobalTheory_TranslNatural_per_add__a3e81ab67d80 (τ : Matrix (Fin g) (Fin g) ℂ) (y x : Fl g) : per τ (y + x) = per τ y + per τ x := by sorry

alias «GlobalTheory».«TranslNatural».«per_add'» := P2M_GlobalTheory_TranslNatural_per_add__a3e81ab67d80
