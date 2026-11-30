-- Prove2me | Theorems.hex_b9.hex_2e.Thm_GlobalTheory_GLm_OpenCell_entN_lt
-- name    : GlobalTheory.GLm.OpenCell.entN_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:35:57.186865+00:00
-- url     : https://prove2.me/theorems/b92e7652-be35-5231-b7c0-5bec1b1339f1
-- title:
--   Open Cell: ent N lt
-- statement:
--   The Open Cell construction uses the ent N lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L13-L14

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.OpenCell.entN_lt {n : ℕ} (M : Mt g n) {i j : ℕ} (hi : i < n) (hj : j < n) : entN M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by sorry
