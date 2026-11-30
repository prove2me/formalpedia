-- Prove2me | Theorems.hex_96.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_threshold_standard_large
-- name    : Formalism.MainNotions.ColumnSystems.Pf.threshold_standard_large
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:54:35.261784+00:00
-- url     : https://prove2.me/theorems/96f339b2-9086-5526-b79a-e9733c91bbc6
-- title:
--   Pf: threshold standard large
-- statement:
--   The Pf construction uses the threshold standard large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L198-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L198-L202

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.threshold_standard_large : TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => 880 ≤ C0 ∧
    ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X := by sorry
