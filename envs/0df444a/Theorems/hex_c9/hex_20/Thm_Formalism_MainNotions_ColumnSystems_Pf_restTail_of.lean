-- Prove2me | Theorems.hex_c9.hex_20.Thm_Formalism_MainNotions_ColumnSystems_Pf_restTail_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restTail_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:55:09.802619+00:00
-- url     : https://prove2.me/theorems/c920b221-3ddf-500c-96a9-78089906b199
-- title:
--   Pf: rest Tail of
-- statement:
--   The Pf construction uses the rest Tail of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L226-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L226-L229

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

theorem Formalism.MainNotions.ColumnSystems.Pf.restTail_of (hCD : ChainDimAt) (hNB : NumBranchAt) (hP : RestPairCount) (hW : RestNotKeptWt) : RestTail := by sorry
