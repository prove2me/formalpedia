-- Prove2me | Theorems.hex_66.hex_11.Thm_GlobalTheory_CurvInterp_conn_dualRev
-- name    : GlobalTheory.CurvInterp.conn_dualRev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:57:43.753451+00:00
-- url     : https://prove2.me/theorems/6611263f-4fdd-5c4d-a89f-434d3d28f574
-- title:
--   Curv Interp: conn dual Rev
-- statement:
--   The Curv Interp construction uses the conn dual Rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L167-L172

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

theorem GlobalTheory.CurvInterp.conn_dualRev {z : Fin e → ℂ} (h : MContDiffAt 1 H z) (hu : IsUnit (H z).det)
    (ξ : Fin e → ℂ) :
    conn (fun x => dualRev (H x)) z ξ = (-(conn H z ξ)ᵀ).submatrix Fin.rev Fin.rev := by sorry
