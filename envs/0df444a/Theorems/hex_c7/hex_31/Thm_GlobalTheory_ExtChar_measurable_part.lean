-- Prove2me | Theorems.hex_c7.hex_31.Thm_GlobalTheory_ExtChar_measurable_part
-- name    : GlobalTheory.ExtChar.measurable_part
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:20:41.840459+00:00
-- url     : https://prove2.me/theorems/c73121bb-5af4-5302-afef-3651df27c499
-- title:
--   Ext Char: measurable part
-- statement:
--   The Ext Char construction uses the measurable part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AestronglyMeasurableExtChar.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AestronglyMeasurableExtChar.lean#L30-L42

import Mathlib
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul
import Definitions.hex_10.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AestronglyMeasurableExtChar
import Theorems.hex_2f.hex_fe.Thm_GlobalTheory_DSSU_borelSpace_SUJ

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
open GlobalTheory GlobalTheory.ExtChar
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_isHaar
  GlobalTheory.SqIntSU.circleHaar_finite GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
  GlobalTheory.SqIntSU.sigmaCompact_special GlobalTheory.DSSU.borelSpace_SUJ
variable {n : ℕ} (ε : Fin n → Bool)
variable [NeZero n]

theorem GlobalTheory.ExtChar.measurable_part (j : ZMod n) : Measurable fun x : UJ ε => part ε x j := by sorry
