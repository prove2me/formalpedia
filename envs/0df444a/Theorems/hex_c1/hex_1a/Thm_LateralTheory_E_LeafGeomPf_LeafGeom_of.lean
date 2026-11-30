-- Prove2me | Theorems.hex_c1.hex_1a.Thm_LateralTheory_E_LeafGeomPf_LeafGeom_of
-- name    : LateralTheory.E.LeafGeomPf.LeafGeom_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:11.057006+00:00
-- url     : https://prove2.me/theorems/c11a8ba2-fc1b-4ef3-bfe9-1320ad0cad2e
-- title:
--   Leaf Geom Pf: Leaf Geom of
-- statement:
--   The Leaf Geom Pf construction uses the Leaf Geom of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPf.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPf.lean#L36-L46

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeomPf

theorem LateralTheory.E.LeafGeomPf.LeafGeom_of (h1 : LeafHalf1) (h2 : LeafHalf2) (hL : LeafLocal) : LateralTheory.E.D2.LeafGeom := by sorry
