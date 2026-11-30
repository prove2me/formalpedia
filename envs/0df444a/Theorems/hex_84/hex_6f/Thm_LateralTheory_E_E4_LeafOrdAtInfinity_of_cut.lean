-- Prove2me | Theorems.hex_84.hex_6f.Thm_LateralTheory_E_E4_LeafOrdAtInfinity_of_cut
-- name    : LateralTheory.E.E4.LeafOrdAtInfinity_of_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:13.562558+00:00
-- url     : https://prove2.me/theorems/846fec71-5e83-5a7b-a1eb-c8510385236a
-- title:
--   E4: Leaf Ord At Infinity of cut
-- statement:
--   The E4 construction uses the Leaf Ord At Infinity of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfF.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfF.lean#L75-L76

import Definitions.hex_31.hex_56.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfE
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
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

theorem LateralTheory.E.E4.LeafOrdAtInfinity_of_cut (hV : LeafOrdInfHom) (hM : LeafMinpolyCoeff) : LeafOrdAtInfinity := by sorry
