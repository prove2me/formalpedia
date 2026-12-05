-- Prove2me | Theorems.hex_6d.hex_0a.Thm_GlobalTheory_LowIrr_blockOp_natAdd
-- name    : GlobalTheory.LowIrr.blockOp_natAdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:45:02.986349+00:00
-- url     : https://prove2.me/theorems/6d0ae429-f7f3-5427-b005-9b00e3dfd222
-- title:
--   Low Irr: block Op nat Add
-- statement:
--   The Low Irr construction uses the block Op nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L47-L49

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

theorem GlobalTheory.LowIrr.blockOp_natAdd (P Q R S : ℕ) (c d : Fin S) :
    blockOp P Q R S (Fin.natAdd R c) (Fin.natAdd R d) = GlobalTheory.Capelli.rowOp ℂ (yS P Q R S) c d := by sorry
