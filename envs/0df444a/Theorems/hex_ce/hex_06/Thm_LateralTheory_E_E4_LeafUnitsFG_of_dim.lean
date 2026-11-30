-- Prove2me | Theorems.hex_ce.hex_06.Thm_LateralTheory_E_E4_LeafUnitsFG_of_dim
-- name    : LateralTheory.E.E4.LeafUnitsFG_of_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:01.640427+00:00
-- url     : https://prove2.me/theorems/ce0666bc-9135-50b4-ac09-e05a500c89ea
-- title:
--   E4: Leaf Units FG of dim
-- statement:
--   The E4 construction uses the Leaf Units FG of dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfC.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfC.lean#L18-L19

import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
import Definitions.hex_b6.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.LeafUnitsFG_of_dim (hD : LeafNoetherDim) (hV : LeafOrdAtInfinity) : LeafUnitsFG := by sorry
