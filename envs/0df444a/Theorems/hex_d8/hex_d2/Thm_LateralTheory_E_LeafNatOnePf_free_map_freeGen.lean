-- Prove2me | Theorems.hex_d8.hex_d2.Thm_LateralTheory_E_LeafNatOnePf_free_map_freeGen
-- name    : LateralTheory.E.LeafNatOnePf.free_map_freeGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:36:04.030326+00:00
-- url     : https://prove2.me/theorems/d8d248fc-7f24-56bf-a07b-b798a41e602d
-- title:
--   Leaf Nat One Pf: free map free Gen
-- statement:
--   The Leaf Nat One Pf construction uses the free map free Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatOnePf.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNatOnePf.lean#L10-L17

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_65.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatOnePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatOnePf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafNatOnePf.free_map_freeGen {P Q : PSh} (g : P ⟶ Q) (U : Scheme.{0}) (x : P.obj (op U)) :
    (((free R).map g).hom.app (op U)).hom (freeGen R P U x) = freeGen R Q U (g.app (op U) x) := by sorry
