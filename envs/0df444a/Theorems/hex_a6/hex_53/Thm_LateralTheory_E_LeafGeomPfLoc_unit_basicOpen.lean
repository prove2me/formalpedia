-- Prove2me | Theorems.hex_a6.hex_53.Thm_LateralTheory_E_LeafGeomPfLoc_unit_basicOpen
-- name    : LateralTheory.E.LeafGeomPfLoc.unit_basicOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:52:03.061182+00:00
-- url     : https://prove2.me/theorems/a6535faa-2e93-5824-b1b4-660932a61752
-- title:
--   Leaf Geom Pf Loc: unit basic Open
-- statement:
--   The Leaf Geom Pf Loc construction uses the unit basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L23-L26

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

theorem LateralTheory.E.LeafGeomPfLoc.unit_basicOpen {X : Scheme.{0}} (f : Scheme.Γ.obj (op X)) :
    IsUnit (Scheme.Γ.map (X.basicOpen f).ι.op f) := by sorry
