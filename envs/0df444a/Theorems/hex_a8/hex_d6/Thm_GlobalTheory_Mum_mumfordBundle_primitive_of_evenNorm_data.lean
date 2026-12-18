-- Prove2me | Theorems.hex_a8.hex_d6.Thm_GlobalTheory_Mum_mumfordBundle_primitive_of_evenNorm_data
-- name    : GlobalTheory.Mum.mumfordBundle_primitive_of_evenNorm_data
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:23:10.648901+00:00
-- url     : https://prove2.me/theorems/a8d6c28b-eeac-5ead-b72b-2d2c73b95a4d
-- title:
--   Mum: mumford Bundle primitive of even Norm data
-- statement:
--   The Mum construction uses the mumford Bundle primitive of even Norm data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundlePrimitiveOfEvenNormData.lean#L26-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundlePrimitiveOfEvenNormData.lean#L26-L56

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_cd.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationCompleteLocalEvenOnTorus
import Definitions.hex_d2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormal
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCpEvenOn
import Definitions.hex_45.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVGeneric
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTripleLinearTorsionIso
import Definitions.hex_c8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUBalanced
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_9a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordAdjointPrimitiveOfTwistStatement
import Definitions.hex_ba.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedDegenerationDataIsoOfMumfordBundleIsoStatement
import Definitions.hex_e5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveDegenerationDataIsoOfPolarisedIsoStatement
import Definitions.hex_6e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbackAlongIdLiesOverDataIsoStatement
import Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomExtOfInducedMapsStatement
import Definitions.hex_49.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundlePrimitiveOfEvenNormData
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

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
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.mumfordBundle_primitive_of_evenNorm_data : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ (O : Type) [CommRing O] [StarRing O] [Module O D.toPre.X] (o : D.toPre.OAct O) (oA : A.OAct O) (oG : RingAct G O), U.toUnifPre.OLinear O o oA oG → ∀ (w : O) (ν : ℕ), w + star w = 1 → w * star w = (ν : O) → 1 ≤ ν → Even ν → TraceFormTwistIso D.toPre o w → LBIso U.LG.L (cubeLB G ![𝟙 G, oG.act w] U.LG.L) := by sorry
