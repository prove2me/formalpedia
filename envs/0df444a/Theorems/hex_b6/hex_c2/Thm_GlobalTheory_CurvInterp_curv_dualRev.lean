-- Prove2me | Theorems.hex_b6.hex_c2.Thm_GlobalTheory_CurvInterp_curv_dualRev
-- name    : GlobalTheory.CurvInterp.curv_dualRev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:44:21.604703+00:00
-- url     : https://prove2.me/theorems/b6c2c0a9-9517-55d9-a94e-ebb6eeb145a0
-- title:
--   Curv Interp: curv dual Rev
-- statement:
--   The Curv Interp construction uses the curv dual Rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L174-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L174-L179

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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
variable {q : ℕ}
variable {e : ℕ} {U : Set (Fin e → ℂ)} {H : (Fin e → ℂ) → Matrix (Fin q) (Fin q) ℂ}

theorem GlobalTheory.CurvInterp.curv_dualRev {z : Fin e → ℂ} (h : MContDiffAt 2 H z) (hu : IsUnit (H z).det)
    (ξ η : Fin e → ℂ) :
    curv (fun x => dualRev (H x)) z ξ η = (-(curv H z ξ η)ᵀ).submatrix Fin.rev Fin.rev := by sorry
