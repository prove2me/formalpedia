-- Prove2me | Theorems.hex_ad.hex_26.Thm_GlobalTheory_Published_discreteSeriesLowestKType_iff
-- name    : GlobalTheory.Published.discreteSeriesLowestKType_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:25:43.622135+00:00
-- url     : https://prove2.me/theorems/ad260eb1-99d3-502b-8e92-464049cbf915
-- title:
--   Published: discrete Series Lowest KType iff
-- statement:
--   The Published construction uses the discrete Series Lowest KType iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesLowestKTypeOfClassification.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/DiscreteSeriesLowestKTypeOfClassification.lean#L45-L55

import Mathlib
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesLowestKTypeOfClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.discreteSeriesLowestKType_iff :
    DiscreteSeriesLowestKType ↔ GlobalTheory.Dec.LowKMultOne ∧ DiscreteSeriesUpqUnique := by sorry
