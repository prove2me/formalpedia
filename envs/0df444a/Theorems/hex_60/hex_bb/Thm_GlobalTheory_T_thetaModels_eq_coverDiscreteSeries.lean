-- Prove2me | Theorems.hex_60.hex_bb.Thm_GlobalTheory_T_thetaModels_eq_coverDiscreteSeries
-- name    : GlobalTheory.T.thetaModels_eq_coverDiscreteSeries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:28:56.914222+00:00
-- url     : https://prove2.me/theorems/60bbff6b-e6f9-502f-93ce-08dd251bc337
-- title:
--   T: theta Models eq cover Discrete Series
-- statement:
--   The T construction uses the theta Models eq cover Discrete Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaModelsEqCoverDiscreteSeriesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaModelsEqCoverDiscreteSeriesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsEqCoverDiscreteSeries
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_af.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsEqCoverDiscreteSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaModels_eq_coverDiscreteSeries : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.ModelsAreCoverSeries D := by sorry
