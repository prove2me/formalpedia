-- Prove2me | Theorems.hex_b3.hex_4d.Thm_P2M_LateralTheory_EtaleFoundations_OfRingsLoc___comp_apply_22744f43cb5c
-- name    : P2M_LateralTheory_EtaleFoundations_OfRingsLoc___comp_apply_22744f43cb5c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:52:24.409013+00:00
-- url     : https://prove2.me/theorems/b34d4009-53cf-58b6-970c-9f3123cad06a
-- title:
--   P2 M Lateral Theory Etale Foundations Of Rings Loc   comp apply 22744f43cb5c: P2 M Lateral Theory Etale Foundations Of Rings Loc   comp apply 22744f43cb5c
-- statement:
--   The P2 M Lateral Theory Etale Foundations Of Rings Loc   comp apply 22744f43cb5c construction uses the P2 M Lateral Theory Etale Foundations Of Rings Loc   comp apply 22744f43cb5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L21-L23

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ea.hex_51.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSections
import Definitions.hex_2f.hex_e8.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSectionsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.OfRingsLoc
variable {R : Type} [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R))
omit [CommRing R]

theorem P2M_LateralTheory_EtaleFoundations_OfRingsLoc___comp_apply_22744f43cb5c {X U : Scheme.{0}} (f : X ⟶ U) (W : X.Opens) (y : X) (h : y ∈ W) :
    (Scheme.Opens.ι W ≫ f) ⟨y, h⟩ = f y := by sorry

alias «LateralTheory».«EtaleFoundations».«OfRingsLoc».«ι_comp_apply» := P2M_LateralTheory_EtaleFoundations_OfRingsLoc___comp_apply_22744f43cb5c
