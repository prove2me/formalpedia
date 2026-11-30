-- Prove2me | Theorems.hex_6e.hex_5d.Thm_LateralTheory_E_LeafCoordsPf_LeafCoords_of
-- name    : LateralTheory.E.LeafCoordsPf.LeafCoords_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:59.068239+00:00
-- url     : https://prove2.me/theorems/6e5de30c-36b9-5250-b657-501794c36a26
-- title:
--   Leaf Coords Pf: Leaf Coords of
-- statement:
--   The Leaf Coords Pf construction uses the Leaf Coords of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L107-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L107-L127

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise

theorem LateralTheory.E.LeafCoordsPf.LeafCoords_of (hPt : LeafCoordsPoint) (hN : LeafNakH) : LeafCoords := by sorry
