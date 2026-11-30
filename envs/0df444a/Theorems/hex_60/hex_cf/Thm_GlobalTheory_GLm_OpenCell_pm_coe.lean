-- Prove2me | Theorems.hex_60.hex_cf.Thm_GlobalTheory_GLm_OpenCell_pm_coe
-- name    : GlobalTheory.GLm.OpenCell.pm_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:53:48.13214+00:00
-- url     : https://prove2.me/theorems/60cf8f42-da95-5d3a-8885-a43b324a1b29
-- title:
--   Open Cell: pm coe
-- statement:
--   The Open Cell construction uses the pm coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L28-L39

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

theorem GlobalTheory.GLm.OpenCell.pm_coe {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((pm g σ : Gn g n) : Mt g n) = Matrix.of fun r j : Fin n => if r = σ j then 1 else 0 := by sorry
