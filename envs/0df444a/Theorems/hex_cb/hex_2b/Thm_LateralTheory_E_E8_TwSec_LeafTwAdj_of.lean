-- Prove2me | Theorems.hex_cb.hex_2b.Thm_LateralTheory_E_E8_TwSec_LeafTwAdj_of
-- name    : LateralTheory.E.E8.TwSec.LeafTwAdj_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:12.245927+00:00
-- url     : https://prove2.me/theorems/cb2b6585-b248-5925-b503-ca454f513e09
-- title:
--   Tw Sec: Leaf Tw Adj of
-- statement:
--   The Tw Sec construction uses the Leaf Tw Adj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwAdjPf.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwAdjPf.lean#L40-L63

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_2d.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwAdjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec

theorem LateralTheory.E.E8.TwSec.LeafTwAdj_of : LeafTwAdj := by sorry
