-- Prove2me | Theorems.hex_5c.hex_df.Thm_GlobalTheory_ExtChar_extChar_scalarMul
-- name    : GlobalTheory.ExtChar.extChar_scalarMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:43:39.753811+00:00
-- url     : https://prove2.me/theorems/5cdf3b49-f237-54f1-bcd1-4a33f1012add
-- title:
--   Ext Char: ext Char scalar Mul
-- statement:
--   The Ext Char construction uses the ext Char scalar Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetUnitScalarMul.lean#L112-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetUnitScalarMul.lean#L112-L117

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

theorem GlobalTheory.ExtChar.extChar_scalarMul (m : ℤ) (Θ' : SUJ ε → ℂ) (z : Circle) (g : SUJ ε) :
    extChar ε m Θ' (scalarMul ε (z, g)) = (z : ℂ) ^ m * avgChar ε m Θ' g := by sorry
