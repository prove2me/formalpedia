-- Prove2me | Theorems.hex_66.hex_1d.Thm_LateralTheory_E_LeafTwistIsoPf_leafLoc
-- name    : LateralTheory.E.LeafTwistIsoPf.leafLoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:35.069673+00:00
-- url     : https://prove2.me/theorems/661dd103-fc44-516a-98fb-88bfb06961d9
-- title:
--   Leaf Twist Iso Pf: leaf Loc
-- statement:
--   The Leaf Twist Iso Pf construction uses the leaf Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwistIsoPf.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwistIsoPf.lean#L13-L15

import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
import Definitions.hex_76.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwInjPf
import Definitions.hex_f7.hex_71.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSurjPf
import Definitions.hex_f7.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_PullMonoPf
import Definitions.hex_09.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfC
import Definitions.hex_06.hex_ba.Def_Development_EtaleCohomology_EtaleSheaves_ClassSecPf
import Definitions.hex_1b.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistIsoPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwistIsoPf

theorem LateralTheory.E.LeafTwistIsoPf.leafLoc : LateralTheory.E.LeafTwistPf.LeafLoc := by sorry
