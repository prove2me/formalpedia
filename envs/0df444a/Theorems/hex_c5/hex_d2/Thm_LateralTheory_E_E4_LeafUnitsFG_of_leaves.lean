-- Prove2me | Theorems.hex_c5.hex_d2.Thm_LateralTheory_E_E4_LeafUnitsFG_of_leaves
-- name    : LateralTheory.E.E4.LeafUnitsFG_of_leaves
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:50.32671+00:00
-- url     : https://prove2.me/theorems/c5d25709-f76b-5b01-8c9f-f5ea28cdd2b6
-- title:
--   E4: Leaf Units FG of leaves
-- statement:
--   The E4 construction uses the Leaf Units FG of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L77-L78

import Definitions.hex_4a.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfA
import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.LeafUnitsFG_of_leaves (hN : LeafNoetherCurve) (hV : LeafOrdAtInfinity) : LeafUnitsFG := by sorry
