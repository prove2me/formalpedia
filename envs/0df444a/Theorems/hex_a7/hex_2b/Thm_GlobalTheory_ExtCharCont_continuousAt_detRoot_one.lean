-- Prove2me | Theorems.hex_a7.hex_2b.Thm_GlobalTheory_ExtCharCont_continuousAt_detRoot_one
-- name    : GlobalTheory.ExtCharCont.continuousAt_detRoot_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:19:39.765443+00:00
-- url     : https://prove2.me/theorems/a72b17de-ca34-56f9-9377-6f69c633cf14
-- title:
--   Ext Char Cont: continuous At det Root one
-- statement:
--   The Ext Char Cont construction uses the continuous At det Root one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L50-L59

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Definitions.hex_b6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousAtDetRootOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtCharCont
open GlobalTheory.ExtChar Polynomial
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.ExtCharCont.continuousAt_detRoot_one : ContinuousAt (detRoot ε) 1 := by sorry
