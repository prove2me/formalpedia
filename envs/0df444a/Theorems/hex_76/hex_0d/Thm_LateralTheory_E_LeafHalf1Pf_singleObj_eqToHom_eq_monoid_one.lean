-- Prove2me | Theorems.hex_76.hex_0d.Thm_LateralTheory_E_LeafHalf1Pf_singleObj_eqToHom_eq_monoid_one
-- name    : LateralTheory.E.LeafHalf1Pf.singleObj_eqToHom_eq_monoid_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:07.79817+00:00
-- url     : https://prove2.me/theorems/760d03cf-43c8-5662-89d7-242235a6a941
-- title:
--   Leaf Half1 Pf: single Obj eq To Hom eq monoid one
-- statement:
--   The Leaf Half1 Pf construction uses the single Obj eq To Hom eq monoid one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L231-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L231-L232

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

theorem LateralTheory.E.LeafHalf1Pf.singleObj_eqToHom_eq_monoid_one {M : Type} [Monoid M] {x y : SingleObj M} (h : x = y) : eqToHom h = (show x ⟶ y from (1 : M)) := by sorry
