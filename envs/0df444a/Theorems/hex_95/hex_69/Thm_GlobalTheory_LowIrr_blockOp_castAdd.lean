-- Prove2me | Theorems.hex_95.hex_69.Thm_GlobalTheory_LowIrr_blockOp_castAdd
-- name    : GlobalTheory.LowIrr.blockOp_castAdd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:06:41.802487+00:00
-- url     : https://prove2.me/theorems/95690f57-1a9c-5b28-bda6-5b2115d84375
-- title:
--   Low Irr: block Op cast Add
-- statement:
--   The Low Irr construction uses the block Op cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L43-L45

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

theorem GlobalTheory.LowIrr.blockOp_castAdd (P Q R S : ℕ) (c d : Fin R) :
    blockOp P Q R S (Fin.castAdd S c) (Fin.castAdd S d) = GlobalTheory.Capelli.rowOp ℂ (zR P Q R S) c d := by sorry
