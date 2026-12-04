-- Prove2me | Theorems.hex_b2.hex_30.Thm_GlobalTheory_ExtCharCont_isRegSS_unitScalar_mul
-- name    : GlobalTheory.ExtCharCont.isRegSS_unitScalar_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:20:27.388058+00:00
-- url     : https://prove2.me/theorems/b230ff55-7e10-5716-b53e-d5bd5c80adcb
-- title:
--   Ext Char Cont: is Reg SS unit Scalar mul
-- statement:
--   The Ext Char Cont construction uses the is Reg SS unit Scalar mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L93-L99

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
variable [NeZero n]

theorem GlobalTheory.ExtCharCont.isRegSS_unitScalar_mul (z : Circle) (y : UJ ε) (h : IsRegSS (ujMat ε y)) :
    IsRegSS (ujMat ε (unitScalar ε z * y)) := by sorry
