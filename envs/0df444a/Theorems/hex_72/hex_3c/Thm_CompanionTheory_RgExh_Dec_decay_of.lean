-- Prove2me | Theorems.hex_72.hex_3c.Thm_CompanionTheory_RgExh_Dec_decay_of
-- name    : CompanionTheory.RgExh.Dec.decay_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:48.515292+00:00
-- url     : https://prove2.me/theorems/723c7996-12e8-5875-b300-6df6d642af3b
-- title:
--   Dec: decay of
-- statement:
--   The Dec construction uses the decay of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/DecayOf.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/DecayOf.lean#L7-L11

import Definitions.hex_df.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_KeepsMul
import Definitions.hex_ca.hex_de.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_DecayOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec
open CompanionTheory.RgExh

theorem CompanionTheory.RgExh.Dec.decay_of (hS : Start) (hJ : Labels) (hL : Back) : StepChar → Decay := by sorry
