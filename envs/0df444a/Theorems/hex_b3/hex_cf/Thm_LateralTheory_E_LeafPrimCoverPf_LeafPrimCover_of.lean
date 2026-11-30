-- Prove2me | Theorems.hex_b3.hex_cf.Thm_LateralTheory_E_LeafPrimCoverPf_LeafPrimCover_of
-- name    : LateralTheory.E.LeafPrimCoverPf.LeafPrimCover_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:19.807066+00:00
-- url     : https://prove2.me/theorems/b3cf796d-74b2-5146-a275-5841cbeb74e4
-- title:
--   Leaf Prim Cover Pf: Leaf Prim Cover of
-- statement:
--   The Leaf Prim Cover Pf construction uses the Leaf Prim Cover of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPrimCoverPf.lean#L87-L87

import Definitions.hex_16.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafOneSpecPf
import Definitions.hex_c0.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafPrimCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafPrimCoverPf

theorem LateralTheory.E.LeafPrimCoverPf.LeafPrimCover_of : LateralTheory.E.LeafOneSpecPf.LeafPrimCover := by sorry
