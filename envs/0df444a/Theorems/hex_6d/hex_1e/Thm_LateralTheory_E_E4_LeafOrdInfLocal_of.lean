-- Prove2me | Theorems.hex_6d.hex_1e.Thm_LateralTheory_E_E4_LeafOrdInfLocal_of
-- name    : LateralTheory.E.E4.LeafOrdInfLocal_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:19:19.575823+00:00
-- url     : https://prove2.me/theorems/6d1ec41c-7eb0-48c7-9ed4-506a84dabac8
-- title:
--   E4: Leaf Ord Inf Local of
-- statement:
--   The E4 construction uses the Leaf Ord Inf Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfLocalPf.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafOrdInfLocalPf.lean#L23-L29

import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
import Definitions.hex_c8.hex_78.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial

theorem LateralTheory.E.E4.LeafOrdInfLocal_of (h1 : LeafFinInf) (h2 : LeafFinVal) (h3 : LeafClearDen) : LeafOrdInfLocal := by sorry
