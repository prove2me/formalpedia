-- Prove2me | Theorems.hex_d3.hex_d2.Thm_LateralTheory_E_LeafGlueTwoPfQS_LeafGlueTwo_of
-- name    : LateralTheory.E.LeafGlueTwoPfQS.LeafGlueTwo_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:12:29.025595+00:00
-- url     : https://prove2.me/theorems/d3d2b86a-1f0e-5beb-b71f-420582cf20c0
-- title:
--   Leaf Glue Two Pf QS: Leaf Glue Two of
-- statement:
--   The Leaf Glue Two Pf QS construction uses the Leaf Glue Two of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L79-L80

import Definitions.hex_2c.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfFP
import Definitions.hex_1e.hex_dc.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfQS
import Theorems.hex_47.hex_77.Thm_LateralTheory_E_LeafGlueTwoPf_LeafGlueTwo_of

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

theorem LateralTheory.E.LeafGlueTwoPfQS.LeafGlueTwo_of : LateralTheory.E.LeafObjGluePf.LeafGlueTwo := by sorry
