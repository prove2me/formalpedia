-- Prove2me | Theorems.hex_86.hex_a3.Thm_GlobalTheory_CMCurveCompare_isLieNormSq_unique
-- name    : GlobalTheory.CMCurveCompare.isLieNormSq_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:44.94528+00:00
-- url     : https://prove2.me/theorems/86a33cdb-c75b-5cbd-9dcf-ef1cd0bde8af
-- title:
--   CMCurve Compare: is Lie Norm Sq unique
-- statement:
--   The CMCurve Compare construction uses the is Lie Norm Sq unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsEtaMeanOfIsKroneckerChar.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsEtaMeanOfIsKroneckerChar.lean#L58-L68

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fb.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveCharacterAction
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_32.hex_63.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmActionPolarisedCurveAdjointConj
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersSqrtNegThreeModFour
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_ff.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianSchemeStatement
import Definitions.hex_b9.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjoint
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointEndomorphismsCubeLBOfDenseFibres
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_8b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvr
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.IndefiniteRowSideFullHecke.LegendreCharacterCMCurves
open GlobalTheory GlobalTheory.CMCurveCompare
variable {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.CMCurveCompare.isLieNormSq_unique {P : Out.PolAV (Sp R)} {v : epsR R ⟶ P.A} (hv : IsTangent v) {s : R →+* ℂ} {x y : ℝ}
    (hx : IsLieNormSq P v s x) (hy : IsLieNormSq P v s y) : y = x := by sorry
