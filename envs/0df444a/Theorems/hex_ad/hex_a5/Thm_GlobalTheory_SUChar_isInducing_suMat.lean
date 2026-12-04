-- Prove2me | Theorems.hex_ad.hex_a5.Thm_GlobalTheory_SUChar_isInducing_suMat
-- name    : GlobalTheory.SUChar.isInducing_suMat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:16:07.997393+00:00
-- url     : https://prove2.me/theorems/ada5ee08-8aca-5c46-8d31-1a9c3c0adb16
-- title:
--   SUChar: is Inducing su Mat
-- statement:
--   The SUChar construction uses the is Inducing su Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacterSUTrivialTwo.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesCharacterSUTrivialTwo.lean#L39-L40

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep repVia CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open GlobalTheory.DSSU (SUJ SUset IsParS IsHCS)
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.SUChar
variable {n : ℕ}

theorem GlobalTheory.SUChar.isInducing_suMat (ε : Fin n → Bool) : Topology.IsInducing (GlobalTheory.Orb.matCoord (suMat ε)) := by sorry
