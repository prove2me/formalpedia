-- Prove2me | Theorems.hex_a4.hex_32.Thm_GlobalTheory_LowIrr_blockOp_castAdd_natAdd
-- name    : GlobalTheory.LowIrr.blockOp_castAdd_natAdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:58.907199+00:00
-- url     : https://prove2.me/theorems/a43211b6-839d-5d94-886f-49a51eabd7c4
-- title:
--   Low Irr: block Op cast Add nat Add
-- statement:
--   The Low Irr construction uses the block Op cast Add nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L51-L53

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

theorem GlobalTheory.LowIrr.blockOp_castAdd_natAdd (P Q R S : ℕ) (c : Fin R) (d : Fin S) :
    blockOp P Q R S (Fin.castAdd S c) (Fin.natAdd R d) = 0 := by sorry
