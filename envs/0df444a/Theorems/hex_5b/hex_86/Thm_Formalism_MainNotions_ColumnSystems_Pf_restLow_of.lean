-- Prove2me | Theorems.hex_5b.hex_86.Thm_Formalism_MainNotions_ColumnSystems_Pf_restLow_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restLow_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:20:55.096898+00:00
-- url     : https://prove2.me/theorems/5b86913f-5c7e-4f6e-b7a3-1299bee144e6
-- title:
--   Pf: rest Low of
-- statement:
--   The Pf construction uses the rest Low of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L70-L77

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_d3.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankOnDigitsCast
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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.restLow_of (hB : BlockRankAt) (hY : DimYAt) (_hCZ : CharZeroAt) (hC : RestCountLow) : RestLow := by sorry
