-- Prove2me | Theorems.hex_9a.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_restExt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restExt_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:51:35.963345+00:00
-- url     : https://prove2.me/theorems/9abbc186-3c2b-5389-9274-4a357a8f7367
-- title:
--   Pf: rest Ext of
-- statement:
--   The Pf construction uses the rest Ext of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ExtendedStatementOfParts.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ExtendedStatementOfParts.lean#L171-L176

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_31.hex_02.Def_Formalism_PolynomialDimension_MultinomialKLog
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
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

theorem Formalism.MainNotions.ColumnSystems.Pf.restExt_of {D : Formalism.BasicNotions.D7} (hRk : RestRk) (hL1 : PartnersToFactors) (hLift : RestLift) (hA2 : RemainderSegmentBoundSecond D) :
    RestExt D := by sorry
