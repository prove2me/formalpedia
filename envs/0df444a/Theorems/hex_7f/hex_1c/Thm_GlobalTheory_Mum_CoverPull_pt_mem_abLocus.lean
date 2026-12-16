-- Prove2me | Theorems.hex_7f.hex_1c.Thm_GlobalTheory_Mum_CoverPull_pt_mem_abLocus
-- name    : GlobalTheory.Mum.CoverPull.pt_mem_abLocus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:54:06.919006+00:00
-- url     : https://prove2.me/theorems/7f1ca60f-bbdc-5497-85fd-8ccb3e73ea80
-- title:
--   Cover Pull: pt mem ab Locus
-- statement:
--   The Cover Pull construction uses the pt mem ab Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedCoverPullbackSemiAbelianModel.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedCoverPullbackSemiAbelianModel.lean#L23-L31

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_e6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModificationClosureOfGraphStatement
import Definitions.hex_fc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalStructureSemiAbelianExtensionStatement
import Definitions.hex_1e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibrePulledSemiAbelianEqAbelianVarietyStatement
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPointOfLiesOverGenericStatement
import Definitions.hex_1a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianSchemeAway
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_51.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedCoverPullbackSemiAbelianModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open Classical
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.CoverPull

theorem GlobalTheory.Mum.CoverPull.pt_mem_abLocus : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [GlobalTheory.ZH.ArithBase o Ω] (S : GlobalTheory.ZH.ThetaSys o Ω) (ρS : S.Real) (M : GlobalTheory.ZH.RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.Over₀ M U₀ → ∀ (Z : GlobalTheory.ZH.ZHOut ρS M U₀ EE) (w : Sp Ω), M.pt w ∈ abLocus Z.G := by sorry
