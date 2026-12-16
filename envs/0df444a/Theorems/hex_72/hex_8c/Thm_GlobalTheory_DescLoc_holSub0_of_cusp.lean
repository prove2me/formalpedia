-- Prove2me | Theorems.hex_72.hex_8c.Thm_GlobalTheory_DescLoc_holSub0_of_cusp
-- name    : GlobalTheory.DescLoc.holSub0_of_cusp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:39:46.453885+00:00
-- url     : https://prove2.me/theorems/728cabec-50ba-562c-bc46-768f0cddd5ad
-- title:
--   Desc Loc: hol Sub0 of cusp
-- statement:
--   The Desc Loc construction uses the hol Sub0 of cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedDescentIntegralFormsOnePlace.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedDescentIntegralFormsOnePlace.lean#L26-L28

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_6b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormIntegralLatticeUnramifiedDescentStatement
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_d6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEmbExt
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
import Definitions.hex_75.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralValuesAlgebraicPointsIffValueNonnegStatement
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ModelAt
import Definitions.hex_a9.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanSteps
import Definitions.hex_a4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniquePlaceBelowOfUnramifiedPlaceOverPrimeStatement
import Definitions.hex_0f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinitePlaceValuationCompRingEquivStatement
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReadingStatement
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundedAtPlaceOfIntegralCoverReadingStatement
import Definitions.hex_05.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumAdelicReadingEqOfTwoBaseChangeDecompsOnCoverStatement
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedDescentIntegralFormsOnePlace
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
open GlobalTheory GlobalTheory.DescLoc

theorem GlobalTheory.DescLoc.holSub0_of_cusp : ∀ (D : D7) (T : CoreJ D) (j : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ T.cuspA j a n, rdU (T.U j T.σ₀) f ∈ holSub0 (T.U j T.σ₀).X (laU (T.U j T.σ₀) a n) := by sorry
