-- Prove2me | Theorems.hex_6c.hex_3e.Thm_LateralTheory_E_LeafGeomPfLoc_projective_bundle_direct_sum_zero_vertex_coordinates_restrict
-- name    : LateralTheory.E.LeafGeomPfLoc.projective_bundle_direct_sum_zero_vertex_coordinates_restrict
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:50.135399+00:00
-- url     : https://prove2.me/theorems/6c3e4cf5-9274-4e3c-9b9b-48427b0f805c
-- title:
--   Leaf Geom Pf Loc: projective bundle direct sum zero vertex coordinates restrict
-- statement:
--   The Leaf Geom Pf Loc construction uses the projective bundle direct sum zero vertex coordinates restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L8-L14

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

theorem LateralTheory.E.LeafGeomPfLoc.projective_bundle_direct_sum_zero_vertex_coordinates_restrict {E : Spc} {a b : ℕ} (V : E ⟶ ofCat (glCat a)) (W : E ⟶ ofCat (glCat b)) {n : ℕ} {X Y : Scheme.{0}}
    (k : Y ⟶ X) (x : Sx (PB (bsumOf V W)) n X) (j : Fin (a + b)) :
    vec0 V W (((PB (bsumOf V W)).obj (op (SimplexCategory.mk n))).map k.op x) j = Scheme.Γ.map k.op (vec0 V W x j) := by sorry
