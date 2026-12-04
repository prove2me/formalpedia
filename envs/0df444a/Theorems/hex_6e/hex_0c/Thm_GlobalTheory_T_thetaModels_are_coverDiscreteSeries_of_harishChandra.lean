-- Prove2me | Theorems.hex_6e.hex_0c.Thm_GlobalTheory_T_thetaModels_are_coverDiscreteSeries_of_harishChandra
-- name    : GlobalTheory.T.thetaModels_are_coverDiscreteSeries_of_harishChandra
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:36:38.366584+00:00
-- url     : https://prove2.me/theorems/6e0c99a6-2904-5bbf-bcf6-b4d72cbf8a17
-- title:
--   T: theta Models are cover Discrete Series of harish Chandra
-- statement:
--   The T construction uses the theta Models are cover Discrete Series of harish Chandra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaModelsAreCoverDiscreteSeriesOfHarishChandraStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaModelsAreCoverDiscreteSeriesOfHarishChandraStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsAreCoverDiscreteSeriesOfHarishChandra
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_08.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaModelsAreCoverDiscreteSeriesOfHarishChandraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaModels_are_coverDiscreteSeries_of_harishChandra : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix.ModelsAreCoverSeries D := by sorry
