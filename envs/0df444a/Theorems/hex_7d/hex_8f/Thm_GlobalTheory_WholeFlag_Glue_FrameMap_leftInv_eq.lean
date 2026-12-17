-- Prove2me | Theorems.hex_7d.hex_8f.Thm_GlobalTheory_WholeFlag_Glue_FrameMap_leftInv_eq
-- name    : GlobalTheory.WholeFlag.Glue.FrameMap.leftInv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:22:57.671356+00:00
-- url     : https://prove2.me/theorems/7d8f7aa2-bcc6-5438-9f09-c906f9e24e12
-- title:
--   Frame Map: left Inv eq
-- statement:
--   The Frame Map construction uses the left Inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameLeftInvMap.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameLeftInvMap.lean#L29-L31

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameLeftInvMap
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul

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
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue GlobalTheory.WholeFlag.Glue.FrameMap
variable {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')

theorem GlobalTheory.WholeFlag.Glue.FrameMap.leftInv_eq {S : Type} [CommRing S] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) S) (τ : Fin g → Fin (g + g)) :
    leftInv U τ = @HMul.hMul (Matrix (Fin g) (Fin g) S) (Matrix (Fin g) (Fin (g + g)) S) (Matrix (Fin g) (Fin (g + g)) S)
      Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (rowSel τ * U : Matrix (Fin g) (Fin g) S)⁻¹ (rowSel τ) := by sorry
