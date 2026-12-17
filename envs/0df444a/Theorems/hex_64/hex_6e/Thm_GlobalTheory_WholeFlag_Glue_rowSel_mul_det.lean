-- Prove2me | Theorems.hex_64.hex_6e.Thm_GlobalTheory_WholeFlag_Glue_rowSel_mul_det
-- name    : GlobalTheory.WholeFlag.Glue.rowSel_mul_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:18:56.99557+00:00
-- url     : https://prove2.me/theorems/646ef542-622a-50e7-a788-e1fdf55a5c9e
-- title:
--   Glue: row Sel mul det
-- statement:
--   The Glue construction uses the row Sel mul det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L99-L105

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.rowSel_mul_det {K : Type} [Field K] {g : ℕ} (H : Matrix (Fin (g + g)) (Fin g) K) (τ : Fin g → Fin (g + g)) :
    Matrix.det ((rowSel τ : Matrix (Fin g) (Fin (g + g)) K) * H) = minorAt H g le_rfl τ := by sorry
