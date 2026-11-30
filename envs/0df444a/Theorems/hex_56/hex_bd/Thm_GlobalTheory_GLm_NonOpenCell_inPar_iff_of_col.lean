-- Prove2me | Theorems.hex_56.hex_bd.Thm_GlobalTheory_GLm_NonOpenCell_inPar_iff_of_col
-- name    : GlobalTheory.GLm.NonOpenCell.inPar_iff_of_col
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:51:38.836639+00:00
-- url     : https://prove2.me/theorems/56bda2af-d036-5e25-b8a2-f337b3efcacd
-- title:
--   Non Open Cell: in Par iff of col
-- statement:
--   The Non Open Cell construction uses the in Par iff of col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WhittakerTermEqZero.lean#L92-L95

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

theorem GlobalTheory.GLm.NonOpenCell.inPar_iff_of_col {M M' : Mt g n} {a : ℕ} {i j : Fin n} (hj : a ≤ (j : ℕ)) (t : ZMod g)
    (h : ∀ r c, M' r c = M r c + if c = j then t * M r i else 0) : InPar a M' ↔ InPar a M := by sorry
