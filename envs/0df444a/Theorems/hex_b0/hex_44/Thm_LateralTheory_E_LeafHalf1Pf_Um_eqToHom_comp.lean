-- Prove2me | Theorems.hex_b0.hex_44.Thm_LateralTheory_E_LeafHalf1Pf_Um_eqToHom_comp
-- name    : LateralTheory.E.LeafHalf1Pf.Um_eqToHom_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:56:09.975779+00:00
-- url     : https://prove2.me/theorems/b044412e-4b66-5067-9076-a53fda5a8b47
-- title:
--   Leaf Half1 Pf: Um eq To Hom comp
-- statement:
--   The Leaf Half1 Pf construction uses the Um eq To Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L77-L79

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

theorem LateralTheory.E.LeafHalf1Pf.Um_eqToHom_comp {N : ℕ} {A : Type} [CommRing A] {u v w : Um N A} (h : u = v) (p : v ⟶ w) :
    (eqToHom h ≫ p).1 = p.1 := by sorry
