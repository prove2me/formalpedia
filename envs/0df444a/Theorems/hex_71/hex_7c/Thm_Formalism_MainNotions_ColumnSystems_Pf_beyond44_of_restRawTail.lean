-- Prove2me | Theorems.hex_71.hex_7c.Thm_Formalism_MainNotions_ColumnSystems_Pf_beyond44_of_restRawTail
-- name    : Formalism.MainNotions.ColumnSystems.Pf.beyond44_of_restRawTail
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:55:59.045302+00:00
-- url     : https://prove2.me/theorems/717cd37f-777c-5309-8038-e661f0b2bab8
-- title:
--   Pf: beyond44 of rest Raw Tail
-- statement:
--   The Pf construction uses the beyond44 of rest Raw Tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Beyond44OfRestRawTail.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Beyond44OfRestRawTail.lean#L8-L8

import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Definitions.hex_5d.hex_19.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Beyond44OfRestRawTail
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

theorem Formalism.MainNotions.ColumnSystems.Pf.beyond44_of_restRawTail (hRT : RestRawTail) : BinomialRatioBeyondThreshold := by sorry
