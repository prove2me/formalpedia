-- Prove2me | Theorems.hex_4c.hex_ff.Thm_GlobalTheory_GLm_NonOpenCell_supFrom_of_col
-- name    : GlobalTheory.GLm.NonOpenCell.supFrom_of_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:26:04.772042+00:00
-- url     : https://prove2.me/theorems/4cff36c1-eefc-4908-8d1e-e2c2d0e0ce82
-- title:
--   Non Open Cell: sup From of col
-- statement:
--   The Non Open Cell construction uses the sup From of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L70-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L70-L90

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

theorem GlobalTheory.GLm.NonOpenCell.supFrom_of_col {M M' : Mt g n} {p q : Fin n} (hpq : (q : ℕ) = p + 1) (t : ZMod g)
    (h : ∀ r c, M' r c = M r c + if c = q then t * M r p else 0) (hM : IsUniUp M) :
    supFrom 0 M' = supFrom 0 M + t := by sorry
