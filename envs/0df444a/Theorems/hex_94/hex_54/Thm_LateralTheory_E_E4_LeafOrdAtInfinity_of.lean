-- Prove2me | Theorems.hex_94.hex_54.Thm_LateralTheory_E_E4_LeafOrdAtInfinity_of
-- name    : LateralTheory.E.E4.LeafOrdAtInfinity_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:00.021604+00:00
-- url     : https://prove2.me/theorems/94548a76-50c9-5c34-936b-59d3a6cf1dc8
-- title:
--   E4: Leaf Ord At Infinity of
-- statement:
--   The E4 construction uses the Leaf Ord At Infinity of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfE.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfE.lean#L14-L43

import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.LeafOrdAtInfinity_of (hV : LeafOrdInfHom) (hI : LeafIntBoth) : LeafOrdAtInfinity := by sorry
