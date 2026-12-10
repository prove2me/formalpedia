-- Prove2me | Theorems.hex_8d.hex_e6.Thm_P2M_GlobalTheory_CompanionTheory_KerPull_Cartier_pullback_comp__6fc681740851
-- name    : P2M_GlobalTheory_CompanionTheory_KerPull_Cartier_pullback_comp__6fc681740851
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:53:05.212002+00:00
-- url     : https://prove2.me/theorems/8de6d98b-3f86-5e22-ab03-2e30ed5b74fb
-- title:
--   P2 M Global Theory Companion Theory Ker Pull Cartier pullback comp  6fc681740851: P2 M Global Theory Companion Theory Ker Pull Cartier pullback comp  6fc681740851
-- statement:
--   The P2 M Global Theory Companion Theory Ker Pull Cartier pullback comp  6fc681740851 construction uses the P2 M Global Theory Companion Theory Ker Pull Cartier pullback comp  6fc681740851 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteCommutativeGroupDualCharacter.lean#L217-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteCommutativeGroupDualCharacter.lean#L217-L221

import Mathlib
import Definitions.hex_73.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TrzCob
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIdPowEqOneOfIsFiniteOfFlat
import Definitions.hex_37.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteCommutativeGroupDualCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus GlobalTheory.CompanionTheory.KerPull
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerPull GlobalTheory.CompanionTheory.KerPull.Cartier
open scoped TensorProduct
open Coalgebra WithConv
variable (k D : Type) [Field k] [CommRing D] [HopfAlgebra k D]
variable [Module.Finite k D] [IsCocomm k D]
variable {k D}

theorem P2M_GlobalTheory_CompanionTheory_KerPull_Cartier_pullback_comp__6fc681740851 {W W' : Over (Sp k)} (f : W' ⟶ W) (x : W ⟶ GD k D) (t : W ⟶ TE k D) :
    f.left.appTop (P x t) = P (f ≫ x) (f ≫ t) := by sorry

alias «GlobalTheory».«CompanionTheory».«KerPull».«Cartier».«pullback_comp₂» := P2M_GlobalTheory_CompanionTheory_KerPull_Cartier_pullback_comp__6fc681740851
