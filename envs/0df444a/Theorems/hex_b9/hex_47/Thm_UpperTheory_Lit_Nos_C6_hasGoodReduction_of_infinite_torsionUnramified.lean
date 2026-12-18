-- Prove2me | Theorems.hex_b9.hex_47.Thm_UpperTheory_Lit_Nos_C6_hasGoodReduction_of_infinite_torsionUnramified
-- name    : UpperTheory.Lit.Nos.C6.hasGoodReduction_of_infinite_torsionUnramified
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:54.436482+00:00
-- url     : https://prove2.me/theorems/b947b627-de31-54e3-ab16-284987491133
-- title:
--   C6: has Good Reduction of infinite torsion Unramified
-- statement:
--   The C6 construction uses the has Good Reduction of infinite torsion Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/HasGoodReductionOfInfiniteTorsionUnramified.lean#L87-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GoodReduction/HasGoodReductionOfInfiniteTorsionUnramified.lean#L87-L118

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_e7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectivePointsLargerFieldGalois
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e7.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullbackDegree_EpsPullbackFst
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
import Definitions.hex_7c.hex_3c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInertiaFixed
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyFieldStatement
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFixedFieldPointOfFixedBySubgroupStatement
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaFixedFieldValuationRingStrictlyHenselianStatement
import Definitions.hex_d9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGoodReductionOfManyRationalTorsionPointsStatement
import Definitions.hex_1f.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GoodReduction_HasGoodReductionOfInfiniteTorsionUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Nos UpperTheory.Lit.Nos.C6
open GlobalTheory

theorem UpperTheory.Lit.Nos.C6.hasGoodReduction_of_infinite_torsionUnramified : ∀ (R K Ω : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [PerfectField (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (V : ValuationSubring Ω), IsAbove R K V.toSubring →
    ∀ (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A →
    {m : ℕ | (m : ResidueField R) ≠ 0 ∧ TorsionUnramified A V m}.Infinite → HasGoodReduction R K A := by sorry
