-- Prove2me | Theorems.hex_6f.hex_3d.Thm_LateralTheory_E_LeafHalf1Pf_Um_comp_eqToHom
-- name    : LateralTheory.E.LeafHalf1Pf.Um_comp_eqToHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:56:04.954626+00:00
-- url     : https://prove2.me/theorems/6f3dff55-8ee4-5d00-85c2-3322993eb7fe
-- title:
--   Leaf Half1 Pf: Um comp eq To Hom
-- statement:
--   The Leaf Half1 Pf construction uses the Um comp eq To Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L73-L75

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.Um_comp_eqToHom {N : ℕ} {A : Type} [CommRing A] {u v w : Um N A} (p : u ⟶ v) (h : v = w) :
    (p ≫ eqToHom h).1 = p.1 := by sorry
