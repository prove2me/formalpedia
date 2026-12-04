-- Prove2me | Theorems.hex_c1.hex_15.Thm_GlobalTheory_LowIrr_blockOp_diag
-- name    : GlobalTheory.LowIrr.blockOp_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:24.041153+00:00
-- url     : https://prove2.me/theorems/c115d2e0-4c31-54db-abe0-7ee95aa5b47b
-- title:
--   Low Irr: block Op diag
-- statement:
--   The Low Irr construction uses the block Op diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L40-L41

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.blockOp_diag (P Q R S : ℕ) (i : Fin (R + S)) :
    blockOp P Q R S i i = GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) i i := by sorry
