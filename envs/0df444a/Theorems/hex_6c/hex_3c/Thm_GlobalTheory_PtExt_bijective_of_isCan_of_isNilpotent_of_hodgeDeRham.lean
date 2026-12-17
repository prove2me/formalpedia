-- Prove2me | Theorems.hex_6c.hex_3c.Thm_GlobalTheory_PtExt_bijective_of_isCan_of_isNilpotent_of_hodgeDeRham
-- name    : GlobalTheory.PtExt.bijective_of_isCan_of_isNilpotent_of_hodgeDeRham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:13:38.87121+00:00
-- url     : https://prove2.me/theorems/6c3c4077-01f9-5106-b201-08911203af9b
-- title:
--   Pt Ext: bijective of is Can of is Nilpotent of hodge De Rham
-- statement:
--   The Pt Ext construction uses the bijective of is Can of is Nilpotent of hodge De Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamToRigidifiedExtensionBijectivePNilpotent.lean#L29-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamToRigidifiedExtensionBijectivePNilpotent.lean#L29-L69

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_6e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDeRhamFreeHodgeSequenceBaseChange
import Definitions.hex_74.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToH1StructureSurjectiveAbelian
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionOfDeRhamClassUnique
import Definitions.hex_e8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfDualMapSurjectiveOfProjective
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfRangeSupSmulTopEqTop
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLevelBijectiveOfPowEqZero
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfPow
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieCompHodgeToOmegaEqLinearFormStatement
import Definitions.hex_0e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusCanonicalLiftPrimitiveHodgeStatement
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeFiltrationToPDivOmegaLinearMapStatement
import Definitions.hex_a5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveHodgeToOmegaSpanModMaximalStatement
import Definitions.hex_85.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeRhamClassOfRigidifiedExtensionStatement
import Definitions.hex_34.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamToRigidifiedExtensionBijectivePNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.bijective_of_isCan_of_isNilpotent_of_hodgeDeRham : GlobalTheory.Published.AbelianHodgeDeRham → ∀ (p : ℕ) [Fact p.Prime]  (R : Type) [CommRing R], IsNilpotent (p : R) → ∀ (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (G : PDivGroup p R) (t : G.TorsionTower A) (L : primDR A →ₗ[R] G.RigExt), (∀ c, IsCan t c (L c)) → Function.Bijective L := by sorry
