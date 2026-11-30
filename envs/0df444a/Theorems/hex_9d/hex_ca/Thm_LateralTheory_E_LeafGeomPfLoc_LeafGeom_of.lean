-- Prove2me | Theorems.hex_9d.hex_ca.Thm_LateralTheory_E_LeafGeomPfLoc_LeafGeom_of
-- name    : LateralTheory.E.LeafGeomPfLoc.LeafGeom_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:35.095059+00:00
-- url     : https://prove2.me/theorems/9dcacd32-2a0d-585d-ab3b-feb9bce5d140
-- title:
--   Leaf Geom Pf Loc: Leaf Geom of
-- statement:
--   The Leaf Geom Pf Loc construction uses the Leaf Geom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L55-L56

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Theorems.hex_c1.hex_1a.Thm_LateralTheory_E_LeafGeomPf_LeafGeom_of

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

theorem LateralTheory.E.LeafGeomPfLoc.LeafGeom_of (h1 : LeafHalf1) (h2 : LeafHalf2) : LateralTheory.E.D2.LeafGeom := by sorry
