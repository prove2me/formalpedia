-- Prove2me | Theorems.hex_4e.hex_16.Thm_LateralTheory_E_LeafTw0LocGenPf_mk_mapDomain
-- name    : LateralTheory.E.LeafTw0LocGenPf.mk_mapDomain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:02:21.704126+00:00
-- url     : https://prove2.me/theorems/4e16090c-9868-5130-b6b4-a17dfd2812c5
-- title:
--   Leaf Tw0 Loc Gen Pf: mk map Domain
-- statement:
--   The Leaf Tw0 Loc Gen Pf construction uses the mk map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTw0LocGenOf.lean#L39-L48

import Definitions.hex_e4.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_Geo
import Definitions.hex_49.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafTw0LocGenOf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTw0LocGenPf
open LateralTheory.E.LeafTw0LocGenPfA LateralTheory.E.LeafTw0LocGenPfB

theorem LateralTheory.E.LeafTw0LocGenPf.mk_mapDomain {q : ℕ} {A B : CommRingCat.{0}} (f : A ⟶ B) (r : Prim q A →₀ ULift.{1} (ZMod q))
    (ζ0 : Prim q A)
    (hrel : ∀ ξ ∈ r.support, (Submodule.Quotient.mk (Finsupp.single (Prim.map f.hom ξ) 1) :
      (Prim q B →₀ ULift.{1} (ZMod q)) ⧸ twRel q 0 B) = Submodule.Quotient.mk (Finsupp.single (Prim.map f.hom ζ0) 1)) :
    (Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map f.hom) r) : (Prim q B →₀ ULift.{1} (ZMod q)) ⧸ twRel q 0 B) =
      (r.sum fun _ c => c) • Submodule.Quotient.mk (Finsupp.single (Prim.map f.hom ζ0) 1) := by sorry
