-- Prove2me | Theorems.hex_51.hex_6e.Thm_GlobalTheory_AbCoh_StepPrim_eq_zero_of_base
-- name    : GlobalTheory.AbCoh.StepPrim.eq_zero_of_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:49:03.018812+00:00
-- url     : https://prove2.me/theorems/516e7c6f-fc40-5b37-9a6e-c740b415beda
-- title:
--   Step Prim: eq zero of base
-- statement:
--   The Step Prim construction uses the eq zero of base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinianLiftAxesWedgeLocal.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinianLiftAxesWedgeLocal.lean#L30-L33

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_4d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeBaseChangeAndSquareStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafCohomologyPullbackCompCupIdStatement
import Definitions.hex_bd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsConstantAfterBaseChangeOfAbelianSStatement
import Definitions.hex_62.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommAlgFunctorCohomologyTwoEqZeroOfIsInitial
import Definitions.hex_ca.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullOverBaseChangeComm
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulResidueFibreClassOfPullbackEqZeroStatement
import Definitions.hex_35.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallExtensionElementMulZeroClassEqZeroStatement
import Definitions.hex_87.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFibreClassEqZeroOfSmulPullbackEqZeroStatement
import Definitions.hex_b9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinianLiftAxesWedgeLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AbCoh GlobalTheory.AbCoh.StepPrim

theorem GlobalTheory.AbCoh.StepPrim.eq_zero_of_base {R : Type} [CommRing R] (a : HO1 (𝟙_ (Over (Sp R))).hom) : a = 0 := by sorry
