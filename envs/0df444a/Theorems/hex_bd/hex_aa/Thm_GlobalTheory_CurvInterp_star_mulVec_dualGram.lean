-- Prove2me | Theorems.hex_bd.hex_aa.Thm_GlobalTheory_CurvInterp_star_mulVec_dualGram
-- name    : GlobalTheory.CurvInterp.star_mulVec_dualGram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:23:01.217576+00:00
-- url     : https://prove2.me/theorems/bdaaa6a2-3188-51c0-afe2-3010fd336a69
-- title:
--   Curv Interp: star mul Vec dual Gram
-- statement:
--   The Curv Interp construction uses the star mul Vec dual Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L22-L25

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CurvInterp.star_mulVec_dualGram {M : Matrix n n ℂ} (hM : IsUnit M.det) (u : n → ℂ) :
    star (Mᵀ *ᵥ (dualGram M *ᵥ star u)) = u := by sorry
