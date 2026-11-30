-- Prove2me | Theorems.hex_67.hex_e8.Thm_GlobalTheory_GLm_NonOpenCell_pm_val
-- name    : GlobalTheory.GLm.NonOpenCell.pm_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:26:34.645844+00:00
-- url     : https://prove2.me/theorems/67e8c1d5-ffeb-528d-af44-0482bb298d25
-- title:
--   Non Open Cell: pm val
-- statement:
--   The Non Open Cell construction uses the pm val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L11-L24

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_2d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WhittakerTermEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.NonOpenCell
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem GlobalTheory.GLm.NonOpenCell.pm_val (σ : Equiv.Perm (Fin n)) :
    ((pm g σ : Gn g n) : Mt g n) = fun r j : Fin n => if r = σ j then 1 else 0 := by sorry
