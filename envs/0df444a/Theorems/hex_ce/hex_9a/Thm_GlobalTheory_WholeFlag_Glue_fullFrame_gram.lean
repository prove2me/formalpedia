-- Prove2me | Theorems.hex_ce.hex_9a.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_gram
-- name    : GlobalTheory.WholeFlag.Glue.fullFrame_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:15:04.074978+00:00
-- url     : https://prove2.me/theorems/ce9aace2-89af-5383-82f6-100a0a15fdc6
-- title:
--   Glue: full Frame gram
-- statement:
--   The Glue construction uses the full Frame gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameGram.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameGram.lean#L10-L29

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_19.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameGram
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.fullFrame_gram : ∀ {R : Type} [CommRing R] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R) (τ : Fin g → Fin (g + g)), IsUnit J.det → IsUnit (rowSel τ * U : Matrix (Fin g) (Fin g) R).det → ∀ (i k : Fin g), ((fullFrame U J (leftInv U τ)).transpose * J * fullFrame U J (leftInv U τ)) (Fin.castAdd g i) (Fin.castAdd g k) = (U.transpose * J * U) i k ∧ ((fullFrame U J (leftInv U τ)).transpose * J * fullFrame U J (leftInv U τ)) (Fin.castAdd g i) (Fin.natAdd g k) = antiDiag R g i k := by sorry
