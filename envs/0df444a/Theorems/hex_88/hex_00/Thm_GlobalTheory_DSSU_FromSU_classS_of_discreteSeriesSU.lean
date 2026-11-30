-- Prove2me | Theorems.hex_88.hex_00.Thm_GlobalTheory_DSSU_FromSU_classS_of_discreteSeriesSU
-- name    : GlobalTheory.DSSU.FromSU.classS_of_discreteSeriesSU
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:34:45.406677+00:00
-- url     : https://prove2.me/theorems/8800584b-7560-561d-afd6-1eff46659b24
-- title:
--   From SU: class S of discrete Series SU
-- statement:
--   The From SU construction uses the class S of discrete Series SU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesClassification.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesClassification.lean#L12-L16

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

theorem GlobalTheory.DSSU.FromSU.classS_of_discreteSeriesSU (h : GlobalTheory.Published.DiscreteSeriesSU) (n : ℕ) (hn : 1 ≤ n) (ε : Fin n → Bool) : ClassS ε := by sorry
