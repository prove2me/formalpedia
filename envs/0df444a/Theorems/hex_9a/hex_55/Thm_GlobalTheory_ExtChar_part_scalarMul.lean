-- Prove2me | Theorems.hex_9a.hex_55.Thm_GlobalTheory_ExtChar_part_scalarMul
-- name    : GlobalTheory.ExtChar.part_scalarMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:09:34.068318+00:00
-- url     : https://prove2.me/theorems/9a55bc1d-5b1e-5b10-830c-a9da11caa101
-- title:
--   Ext Char: part scalar Mul
-- statement:
--   The Ext Char construction uses the part scalar Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetUnitScalarMul.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetUnitScalarMul.lean#L102-L110

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S
open GlobalTheory.DSSU (SUJ)
open GlobalTheory.SqIntSU (scalarMul unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtChar
variable {n : ℕ} (ε : Fin n → Bool) [NeZero n]

theorem GlobalTheory.ExtChar.part_scalarMul (z : Circle) (g : SUJ ε) (i : ZMod n)
    (h : ∀ j, root ε (scalarMul ε (z, g)) j = z * ZMod.toCircle (i + j)) (j : ZMod n) :
    part ε (scalarMul ε (z, g)) j = cen ε (i + j) * g := by sorry
