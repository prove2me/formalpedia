-- Prove2me | Theorems.hex_6e.hex_55.Thm_LateralTheory_E_L_prim_locPf_eq_of_unit_kill
-- name    : LateralTheory.E.L_prim_locPf.eq_of_unit_kill
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:13.238706+00:00
-- url     : https://prove2.me/theorems/6e55007b-78bf-5a00-b671-0716ea089e98
-- title:
--   L prim loc Pf: eq of unit kill
-- statement:
--   The L prim loc Pf construction uses the eq of unit kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L169-L173

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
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
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf

theorem LateralTheory.E.L_prim_locPf.eq_of_unit_kill {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {f x y : A} {n : ℕ}
    (hn : f ^ n * (x - y) = 0) (hu : IsUnit (φ f)) : φ x = φ y := by sorry
