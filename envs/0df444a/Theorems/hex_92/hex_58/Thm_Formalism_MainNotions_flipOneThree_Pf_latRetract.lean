-- Prove2me | Theorems.hex_92.hex_58.Thm_Formalism_MainNotions_flipOneThree_Pf_latRetract
-- name    : Formalism.MainNotions.flipOneThree.Pf.latRetract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:23.672842+00:00
-- url     : https://prove2.me/theorems/9258825a-344d-5968-9254-17d68556de68
-- title:
--   Pf: lat Retract
-- statement:
--   The Pf construction uses the lat Retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudPropOfMapsBasis.lean#L8-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudPropOfMapsBasis.lean#L8-L101

import Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
import Definitions.hex_ab.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatRetract
import Definitions.hex_a3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsBasis
import Theorems.hex_44.hex_37.Thm_Formalism_MainNotions_flipOneThree_Pf_KP_latRetract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.latRetract : LatRetract := by sorry
