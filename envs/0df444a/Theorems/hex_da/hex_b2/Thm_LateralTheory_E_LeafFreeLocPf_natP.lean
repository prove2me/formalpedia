-- Prove2me | Theorems.hex_da.hex_b2.Thm_LateralTheory_E_LeafFreeLocPf_natP
-- name    : LateralTheory.E.LeafFreeLocPf.natP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:43.132262+00:00
-- url     : https://prove2.me/theorems/dab2aa0f-99cd-5064-b7a8-a88b413a113a
-- title:
--   Leaf Free Loc Pf: nat P
-- statement:
--   The Leaf Free Loc Pf construction uses the nat P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFreeLocPf.lean#L67-L71

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf

theorem LateralTheory.E.LeafFreeLocPf.natP (R : Type) [CommRing R] {X Y : PSh} (φ : X ⟶ Y) {V T : Scheme.{0}} (k : V ⟶ T)
    (z : ((freeP R).obj X).obj (op T)) :
    (((freeP R).map φ).app (op V)).hom ((((freeP R).obj X).map k.op).hom z) =
      (((freeP R).obj Y).map k.op).hom ((((freeP R).map φ).app (op T)).hom z) := by sorry
