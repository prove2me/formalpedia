-- Prove2me | Theorems.hex_89.hex_12.Thm_GlobalTheory_ExtCharCont_continuousAt_avgChar
-- name    : GlobalTheory.ExtCharCont.continuousAt_avgChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:18:50.97429+00:00
-- url     : https://prove2.me/theorems/89121b9b-1baf-5a5f-8118-4db90b5b877c
-- title:
--   Ext Char Cont: continuous At avg Char
-- statement:
--   The Ext Char Cont construction uses the continuous At avg Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousAtDetRootOne.lean#L101-L110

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

theorem GlobalTheory.ExtCharCont.continuousAt_avgChar (m : ℤ) (Θ' : SUJ ε → ℂ)
    (hΘ : ∀ g : SUJ ε, IsRegSS (suMat ε g) → ContinuousAt Θ' g) (g : SUJ ε) (hg : IsRegSS (suMat ε g)) :
    ContinuousAt (avgChar ε m Θ') g := by sorry
