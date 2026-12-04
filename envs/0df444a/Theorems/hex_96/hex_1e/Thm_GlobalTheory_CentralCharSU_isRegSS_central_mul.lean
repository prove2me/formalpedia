-- Prove2me | Theorems.hex_96.hex_1e.Thm_GlobalTheory_CentralCharSU_isRegSS_central_mul
-- name    : GlobalTheory.CentralCharSU.isRegSS_central_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:14.406506+00:00
-- url     : https://prove2.me/theorems/961e9cfb-331e-5097-8af3-9cf657068c4a
-- title:
--   Central Char SU: is Reg SS central mul
-- statement:
--   The Central Char SU construction uses the is Reg SS central mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L42-L55

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_64.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparableCharpolyConstSmul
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
open GlobalTheory.SqIntSU (scalarMul circleHaar)
noncomputable section
open GlobalTheory GlobalTheory.CentralCharSU
attribute [local instance] GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special

theorem GlobalTheory.CentralCharSU.isRegSS_central_mul {n : ℕ} {ε : Fin n → Bool} {c : SUJ ε} {ζ : ℂ}
    (hc : suMat ε c = ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) {g : SUJ ε} (hg : IsRegSS (suMat ε g)) :
    IsRegSS (suMat ε (c * g)) := by sorry
