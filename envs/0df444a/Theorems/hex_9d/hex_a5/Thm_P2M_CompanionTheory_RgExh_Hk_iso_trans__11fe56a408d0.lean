-- Prove2me | Theorems.hex_9d.hex_a5.Thm_P2M_CompanionTheory_RgExh_Hk_iso_trans__11fe56a408d0
-- name    : P2M_CompanionTheory_RgExh_Hk_iso_trans__11fe56a408d0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T12:46:11.334473+00:00
-- url     : https://prove2.me/theorems/9da56d02-31a5-41d0-bc7d-2d3da863298c
-- title:
--   P2 M Companion Theory Rg Exh Hk iso trans  11fe56a408d0: P2 M Companion Theory Rg Exh Hk iso trans  11fe56a408d0
-- statement:
--   The P2 M Companion Theory Rg Exh Hk iso trans  11fe56a408d0 construction uses the P2 M Companion Theory Rg Exh Hk iso trans  11fe56a408d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/TensorReflections/PiIsoTensVd.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/HeckeAlgebraActions/TensorReflections/PiIsoTensVd.lean#L17-L20

import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_30.hex_17.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_TensorReflections_PiIsoTensVd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
variable {n : ℕ}

theorem P2M_CompanionTheory_RgExh_Hk_iso_trans__11fe56a408d0 {X X' X'' : GMod n} (h : Iso X X') (h' : Iso X' X'') : Iso X X'' := by sorry

alias «CompanionTheory».«RgExh».«Hk».«iso_trans'» := P2M_CompanionTheory_RgExh_Hk_iso_trans__11fe56a408d0
