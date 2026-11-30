-- Prove2me | Theorems.hex_a4.hex_dd.Thm_LateralTheory_E_E8_TwSec_LeafTwGen_of
-- name    : LateralTheory.E.E8.TwSec.LeafTwGen_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:01.252655+00:00
-- url     : https://prove2.me/theorems/a4dd1b2f-6130-530a-b6bd-754d9ef5d270
-- title:
--   Tw Sec: Leaf Tw Gen of
-- statement:
--   The Tw Sec construction uses the Leaf Tw Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwGenPf.lean#L122-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwGenPf.lean#L122-L158

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_e3.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwGenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec
open Gen

theorem LateralTheory.E.E8.TwSec.LeafTwGen_of : LeafTwGen := by sorry
