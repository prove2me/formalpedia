-- Prove2me | Theorems.hex_9c.hex_7e.Thm_GlobalTheory_CurvInterp_le_of_sq_le_mul
-- name    : GlobalTheory.CurvInterp.le_of_sq_le_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:54:19.902402+00:00
-- url     : https://prove2.me/theorems/9c7e1b08-2483-59c3-becb-eb2c78dd52f7
-- title:
--   Curv Interp: le of sq le mul
-- statement:
--   The Curv Interp construction uses the le of sq le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L39-L42

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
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

theorem GlobalTheory.CurvInterp.le_of_sq_le_mul {N a : ℝ} (hN : 0 ≤ N) (ha : 0 ≤ a) (h : N ^ 2 ≤ a * N) : N ≤ a := by sorry
