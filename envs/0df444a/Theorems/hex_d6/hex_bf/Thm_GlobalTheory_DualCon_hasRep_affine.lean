-- Prove2me | Theorems.hex_d6.hex_bf.Thm_GlobalTheory_DualCon_hasRep_affine
-- name    : GlobalTheory.DualCon.hasRep_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:26.824273+00:00
-- url     : https://prove2.me/theorems/d6bf2886-c0dc-51ca-9cb3-f6d5d6822c7d
-- title:
--   Dual Con: has Rep affine
-- statement:
--   The Dual Con construction uses the has Rep affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDualRepresentableAffineBase.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDualRepresentableAffineBase.lean#L16-L22

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubring
import Definitions.hex_0c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeFiniteTypeStatement
import Definitions.hex_06.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeBisStatement
import Definitions.hex_0a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeGrpPullbackIffStatement
import Definitions.hex_81.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDualRepresentableAffineBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualCon

theorem GlobalTheory.DualCon.hasRep_affine : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → HasRep A g (𝟙_ _) := by sorry
