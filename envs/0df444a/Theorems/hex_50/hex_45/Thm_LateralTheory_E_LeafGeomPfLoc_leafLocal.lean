-- Prove2me | Theorems.hex_50.hex_45.Thm_LateralTheory_E_LeafGeomPfLoc_leafLocal
-- name    : LateralTheory.E.LeafGeomPfLoc.leafLocal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:52:04.19306+00:00
-- url     : https://prove2.me/theorems/5045f983-9718-50bb-887e-afd38fbbbcd4
-- title:
--   Leaf Geom Pf Loc: leaf Local
-- statement:
--   The Leaf Geom Pf Loc construction uses the leaf Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L28-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L28-L53

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeomPfLoc

theorem LateralTheory.E.LeafGeomPfLoc.leafLocal : LeafLocal := by sorry
