-- Prove2me | Theorems.hex_ab.hex_22.Thm_Formalism_MainNotions_ColumnSystems_Pf_restUp_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restUp_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:24:15.5254+00:00
-- url     : https://prove2.me/theorems/ab228499-e671-56be-861f-0267548802f2
-- title:
--   Pf: rest Up of
-- statement:
--   The Pf construction uses the rest Up of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RankOnDigitsCast.lean#L61-L68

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

theorem Formalism.MainNotions.ColumnSystems.Pf.restUp_of (hB : BlockRankAt) (hY : DimYAt) (_hCZ : CharZeroAt) (hC : RestCountUp) : RestUp := by sorry
