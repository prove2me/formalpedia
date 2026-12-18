-- Prove2me | Theorems.hex_6c.hex_54.Thm_GlobalTheory_Mum_EvenPackage_jK_sq
-- name    : GlobalTheory.Mum.EvenPackage.jK_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T04:02:03.796509+00:00
-- url     : https://prove2.me/theorems/6c54b18d-c2e5-5409-ad78-b75887a7b157
-- title:
--   Even Package: j K sq
-- statement:
--   The Even Package construction uses the j K sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicalStructureOfGenericPolarisationE.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicalStructureOfGenericPolarisationE.lean#L26-L31

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_d0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordOfGenericExtension
import Definitions.hex_b6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMumfordBundlePullbackGrpPullback
import Definitions.hex_f0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinExtTqClosedFibre
import Definitions.hex_2c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalSymmetricStructureOfGenericSymmetri
import Definitions.hex_85.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianOfIsGrpPullback
import Definitions.hex_5a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricOfLineBundleIsoPullGroupHom
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_ef.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalStructureOfGenericPolarisationE
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EvenPackage
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {ρ : R →+* R'}

theorem GlobalTheory.Mum.EvenPackage.jK_sq (hρ : Function.Injective ρ) : jK R' ≫ spMap ρ =
    spMap (IsFractionRing.map (K := FractionRing R) (L := FractionRing R') hρ) ≫ jK R := by sorry
