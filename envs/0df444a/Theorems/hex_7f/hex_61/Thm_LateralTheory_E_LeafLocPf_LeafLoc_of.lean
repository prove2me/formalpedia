-- Prove2me | Theorems.hex_7f.hex_61.Thm_LateralTheory_E_LeafLocPf_LeafLoc_of
-- name    : LateralTheory.E.LeafLocPf.LeafLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:57.528051+00:00
-- url     : https://prove2.me/theorems/7f610638-00be-5ac8-8bc8-bf3c9b0ea742
-- title:
--   Leaf Loc Pf: Leaf Loc of
-- statement:
--   The Leaf Loc Pf construction uses the Leaf Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocPf.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocPf.lean#L22-L24

import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafLocPf

theorem LateralTheory.E.LeafLocPf.LeafLoc_of (hO : LocOver) : LateralTheory.E.LeafTwistPf.LeafLoc := by sorry
