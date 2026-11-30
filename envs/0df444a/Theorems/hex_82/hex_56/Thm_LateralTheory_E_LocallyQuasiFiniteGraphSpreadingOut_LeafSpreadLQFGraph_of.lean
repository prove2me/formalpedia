-- Prove2me | Theorems.hex_82.hex_56.Thm_LateralTheory_E_LocallyQuasiFiniteGraphSpreadingOut_LeafSpreadLQFGraph_of
-- name    : LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.LeafSpreadLQFGraph_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:30.920153+00:00
-- url     : https://prove2.me/theorems/8256a091-f822-5026-b5ed-58a232da43ef
-- title:
--   Locally Quasi Finite Graph Spreading Out: Leaf Spread LQFGraph of
-- statement:
--   The Locally Quasi Finite Graph Spreading Out construction uses the Leaf Spread LQFGraph of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadLQFGraphOf.lean#L28-L48

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_b6.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFGraphOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut

theorem LateralTheory.E.LocallyQuasiFiniteGraphSpreadingOut.LeafSpreadLQFGraph_of (hM : LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFMap) :
    LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadLQFGraph := by sorry
