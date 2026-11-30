-- Prove2me | Theorems.hex_8c.hex_07.Thm_GlobalTheory_OrbitUnfold_ConjSelf_val_smul
-- name    : GlobalTheory.OrbitUnfold.ConjSelf.val_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:38:18.724075+00:00
-- url     : https://prove2.me/theorems/8c073a7a-7393-4840-b648-f6540c4b81a1
-- title:
--   Conj Self: val smul
-- statement:
--   The Conj Self construction uses the val smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerEqCentralizer.lean#L31-L31

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open GlobalTheory.OrbitUnfold.ConjSelf
variable {Γ : Type} [Group Γ]

theorem GlobalTheory.OrbitUnfold.ConjSelf.val_smul (η : Γ) (γ : ConjSelf Γ) : val (η • γ) = η * val γ * η⁻¹ := by sorry
