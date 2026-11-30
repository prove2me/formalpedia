-- Prove2me | Theorems.hex_66.hex_da.Thm_Formalism_MainNotions_flipOneThree_Pf_restOddTops
-- name    : Formalism.MainNotions.flipOneThree.Pf.restOddTops
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:33.847013+00:00
-- url     : https://prove2.me/theorems/66da5e15-f0b7-59bf-b9e4-ffcc243d49e9
-- title:
--   Pf: rest Odd Tops
-- statement:
--   The Pf construction uses the rest Odd Tops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OddTops.lean#L231-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OddTops.lean#L231-L255

import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
import Definitions.hex_8d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OddTops
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
open Classical

theorem Formalism.MainNotions.flipOneThree.Pf.restOddTops : RestOddTops := by sorry
