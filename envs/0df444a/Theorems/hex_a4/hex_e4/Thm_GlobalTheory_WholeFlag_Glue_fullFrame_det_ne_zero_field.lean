-- Prove2me | Theorems.hex_a4.hex_e4.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_det_ne_zero_field
-- name    : GlobalTheory.WholeFlag.Glue.fullFrame_det_ne_zero_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:20:10.04066+00:00
-- url     : https://prove2.me/theorems/a4e4f9b2-7c5c-547b-bbc6-ba445b5c5db7
-- title:
--   Glue: full Frame det ne zero field
-- statement:
--   The Glue construction uses the full Frame det ne zero field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetNeZero.lean#L40-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetNeZero.lean#L40-L72

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetNeZero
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

theorem GlobalTheory.WholeFlag.Glue.fullFrame_det_ne_zero_field {κ : Type} [Field κ] {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) κ)
    (Lft : Matrix (Fin g) (Fin (g + g)) κ) (J : Matrix (Fin (g + g)) (Fin (g + g)) κ) (hJ : IsUnit J.det)
    (hL : Lft * U = 1) (hU : U.transpose * J * U = 0) : (fullFrame U J Lft).det ≠ 0 := by sorry
