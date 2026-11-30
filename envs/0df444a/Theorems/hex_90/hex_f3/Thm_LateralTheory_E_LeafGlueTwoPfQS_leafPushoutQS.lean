-- Prove2me | Theorems.hex_90.hex_f3.Thm_LateralTheory_E_LeafGlueTwoPfQS_leafPushoutQS
-- name    : LateralTheory.E.LeafGlueTwoPfQS.leafPushoutQS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:11:39.337372+00:00
-- url     : https://prove2.me/theorems/90f3f975-74b1-52f6-a6f8-7dc669e2156b
-- title:
--   Leaf Glue Two Pf QS: leaf Pushout QS
-- statement:
--   The Leaf Glue Two Pf QS construction uses the leaf Pushout QS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L26-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L26-L77

import Definitions.hex_2c.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfFP
import Definitions.hex_1e.hex_dc.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfQS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology GlobalTheory.GlueModels LateralTheory.E.LeafGlueTwoPfFP
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueTwoPfQS
set_option backward.isDefEq.respectTransparency false

theorem LateralTheory.E.LeafGlueTwoPfQS.leafPushoutQS : LeafPushoutQS := by sorry
