-- Prove2me | Theorems.hex_73.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_restAlt2_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restAlt2_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:57:01.050129+00:00
-- url     : https://prove2.me/theorems/737cbd67-1fbc-47f5-8534-ea98328d62b2
-- title:
--   Pf: rest Alt2 of
-- statement:
--   The Pf construction uses the rest Alt2 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L384-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FirstCoefficientFacts.lean#L384-L396

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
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

theorem Formalism.MainNotions.ColumnSystems.Pf.restAlt2_of {D : Formalism.BasicNotions.D7} (hSeg : RestSegLow) (hDim : DimHHAt) (hCZ : CharZeroAt) : RemainderSegmentBoundSecond D := by sorry
