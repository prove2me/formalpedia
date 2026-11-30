-- Prove2me | Theorems.hex_c7.hex_1f.Thm_LateralTheory_CohomologicalPurity_freePresheaf_obj_map_freeMk
-- name    : LateralTheory.CohomologicalPurity.freePresheaf_obj_map_freeMk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:50.882902+00:00
-- url     : https://prove2.me/theorems/c71f8a8f-d82d-45e8-96bf-7764278a6e5d
-- title:
--   Cohomological Purity: free Presheaf obj map free Mk
-- statement:
--   The Cohomological Purity construction uses the free Presheaf obj map free Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L48-L50

import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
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
open LateralTheory LateralTheory.CohomologicalPurity
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.freePresheaf_obj_map_freeMk (R : Type) [CommRing R] (B : PSh) {V W : Scheme.{0}ᵒᵖ} (g : V ⟶ W) (x : B.obj V) :
    ((freeP R).obj B).map g (ModuleCat.freeMk (ULift.up x)) = ModuleCat.freeMk (ULift.up (B.map g x)) := by sorry
