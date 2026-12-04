-- Prove2me | Theorems.hex_96.hex_5a.Thm_GlobalTheory_SiegelSqrt_pushHom_bijective
-- name    : GlobalTheory.SiegelSqrt.pushHom_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:49.414695+00:00
-- url     : https://prove2.me/theorems/965aa64c-ff59-5b28-8f89-73a3a94e615f
-- title:
--   Siegel Sqrt: push Hom bijective
-- statement:
--   The Siegel Sqrt construction uses the push Hom bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSymmetricSqrtPrincipalSiegelFiniteEtale.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSymmetricSqrtPrincipalSiegelFiniteEtale.lean#L29-L29

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_9a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelSmoothOfRelativeDimensionCharZeroStatement
import Definitions.hex_2c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteEtaleCoverConstantTorsionStatement
import Definitions.hex_76.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundleStatement
import Definitions.hex_f1.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundleStatement
import Definitions.hex_8d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LamIsoOfDoublingPullbackEqDiagonalSqStatement
import Definitions.hex_64.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPrincipalPolarizationSymmetricSquareRootStatement
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_38.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtale
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SiegelSqrt
open GlobalTheory.SiegelPullComp GlobalTheory.SiegelRingChange
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {f : S' ⟶ S} {φ : A'.left ⟶ A.left}

theorem GlobalTheory.SiegelSqrt.pushHom_bijective (h : IsGrpPullback A' A f φ) (T : Over S') : Function.Bijective (pushHom h T) := by sorry
