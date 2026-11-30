-- Prove2me | Theorems.hex_5a.hex_01.Thm_GlobalTheory_DSSU_FromSU_discreteSeriesClassification_of_SU
-- name    : GlobalTheory.DSSU.FromSU.discreteSeriesClassification_of_SU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:34:55.416112+00:00
-- url     : https://prove2.me/theorems/5a013e00-9b0b-595e-a5b3-8e881035a82d
-- title:
--   From SU: discrete Series Classification of SU
-- statement:
--   The From SU construction uses the discrete Series Classification of SU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesClassification.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesClassification.lean#L18-L25

import Mathlib
import Definitions.hex_e6.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesSUIff_172eced74ecd2d8f
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitaryStatement
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationUnitaryOfFullStatement
import Definitions.hex_66.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationRankOneStatement
import Definitions.hex_30.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesClassification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DSSU
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.FromSU

theorem GlobalTheory.DSSU.FromSU.discreteSeriesClassification_of_SU :
    GlobalTheory.Published.DiscreteSeriesSU → GlobalTheory.Published.DiscreteSeriesClassification := by sorry
