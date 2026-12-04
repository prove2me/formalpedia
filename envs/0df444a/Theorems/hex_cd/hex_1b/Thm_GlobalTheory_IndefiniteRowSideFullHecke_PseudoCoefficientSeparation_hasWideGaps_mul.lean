-- Prove2me | Theorems.hex_cd.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PseudoCoefficientSeparation_hasWideGaps_mul
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation.hasWideGaps_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:19.61848+00:00
-- url     : https://prove2.me/theorems/cd1b0ebf-b6f3-5f7d-96fe-4be4dedb7ee7
-- title:
--   Pseudo Coefficient Separation: has Wide Gaps mul
-- statement:
--   The Pseudo Coefficient Separation construction uses the has Wide Gaps mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PseudoCoefficientSeparation.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PseudoCoefficientSeparation.lean#L35-L44

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (UJ)
open Formalism.MainNotions.S (IsURepOn UJset allPos)
open GlobalTheory.Dec (HasInfChar IsSqIntIrr UEquiv)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open GlobalTheory.OpTrace (HasTrace repOp)
open GlobalTheory.RealInd (IsIrrAdm groupRep)
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation

theorem GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation.hasWideGaps_mul (r : ℕ) : HasWideGaps fun i : Fin r => -((r : ℤ) * (i : ℕ)) := by sorry
