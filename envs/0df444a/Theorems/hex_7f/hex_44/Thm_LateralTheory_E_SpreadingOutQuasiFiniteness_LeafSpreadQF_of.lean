-- Prove2me | Theorems.hex_7f.hex_44.Thm_LateralTheory_E_SpreadingOutQuasiFiniteness_LeafSpreadQF_of
-- name    : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadQF_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:38.68329+00:00
-- url     : https://prove2.me/theorems/7f448d28-d916-580f-8101-3393959a4be5
-- title:
--   Spreading Out Quasi Finiteness: Leaf Spread QF of
-- statement:
--   The Spreading Out Quasi Finiteness construction uses the Leaf Spread QF of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFiniteness.lean#L53-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpreadingOutQuasiFiniteness.lean#L53-L93

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutQuasiFiniteness

theorem LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadQF_of (hSep : LateralTheory.E.LeafSpreadProperPf.LeafSpreadSeparated) (hSm : LeafSpreadSmooth1)
    (hG : LeafSpreadLQFGraph) (hM : LeafSpreadLQFMap) (hB : LeafBaseChangePreR) :
    LateralTheory.E.QuasiFiniteDescent.LeafSpreadQF := by sorry
