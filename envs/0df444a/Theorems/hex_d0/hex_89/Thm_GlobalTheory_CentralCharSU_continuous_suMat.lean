-- Prove2me | Theorems.hex_d0.hex_89.Thm_GlobalTheory_CentralCharSU_continuous_suMat
-- name    : GlobalTheory.CentralCharSU.continuous_suMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:27.172222+00:00
-- url     : https://prove2.me/theorems/d089da26-2805-59d6-b746-56d32e98d12b
-- title:
--   Central Char SU: continuous su Mat
-- statement:
--   The Central Char SU construction uses the continuous su Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeparableCharpolyConstSmul.lean#L57-L58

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

theorem GlobalTheory.CentralCharSU.continuous_suMat {n : ℕ} (ε : Fin n → Bool) : Continuous (suMat ε) := by sorry
