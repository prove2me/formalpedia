-- Prove2me | Theorems.hex_d1.hex_d3.Thm_GlobalTheory_T_full_frame_det_isUnit_of_isotropic
-- name    : GlobalTheory.T.full_frame_det_isUnit_of_isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:14:09.678588+00:00
-- url     : https://prove2.me/theorems/d1d39be2-ccf1-587f-909f-b04905dcff8f
-- title:
--   T: full frame det is Unit of isotropic
-- statement:
--   The T construction uses the full frame det is Unit of isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetIsUnitOfIsotropicStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetIsUnitOfIsotropicStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropic
import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_ff.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropicStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.full_frame_det_isUnit_of_isotropic : ∀ {R : Type} [CommRing R] [IsLocalRing R] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R) (τ : Fin g → Fin (g + g)), IsUnit J.det → IsUnit (rowSel τ * U : Matrix (Fin g) (Fin g) R).det → (∀ i k, (U.transpose * J * U) i k ∈ IsLocalRing.maximalIdeal R) → IsUnit (fullFrame U J (leftInv U τ)).det := by sorry
