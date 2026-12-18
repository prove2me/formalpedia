-- Prove2me | Theorems.hex_d7.hex_bf.Thm_GlobalTheory_LatChain_unit_of_frames
-- name    : GlobalTheory.LatChain.unit_of_frames
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:46:43.042579+00:00
-- url     : https://prove2.me/theorems/d7bf0613-ea6e-5b88-abb9-7e81c2f510fe
-- title:
--   Lat Chain: unit of frames
-- statement:
--   The Lat Chain construction uses the unit of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedMetricArithmeticFunctionShift.lean#L100-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedMetricArithmeticFunctionShift.lean#L100-L162

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_da.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModpFramesPullback
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalCoordinatesExtendProjectiveSpace
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_b4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionUnitsGenericOpen
import Definitions.hex_78.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCovers
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverFunctionFieldEmbeddingStatement
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusInverseStatement
import Definitions.hex_32.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProductsStatement
import Definitions.hex_e7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmithNormalFormOfNonsingularStatement
import Definitions.hex_87.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPidSubringPIntegralStatement
import Definitions.hex_aa.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PIntegralRegularOnCoverStatement
import Definitions.hex_74.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverIntegralMatrixConjugationStatement
import Definitions.hex_99.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSectionWithNormsStatement
import Definitions.hex_1c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsCompareOfScaledLocalNormsStatement
import Definitions.hex_d2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorTrivialAwayFromBadPrimesStatement
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsPullbackAlongCoverMapStatement
import Definitions.hex_53.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGeneratorsCohereNearPointStatement
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransitionMatrixOfGeneratorsStatement
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoherentOfCrossWithBoundedInverseStatement
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovesOfLinkedSectionsStatement
import Definitions.hex_21.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovesEquivalenceStatement
import Definitions.hex_c4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMovesOverFinitePrimesStatement
import Definitions.hex_03.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverRegularisingFunctionsStatement
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinkedOfGeneratorMultiplicationStatement
import Definitions.hex_eb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedMetricArithmeticFunctionShift
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain

theorem GlobalTheory.LatChain.unit_of_frames {K : Type} [Field K] {N : ℕ} {R : Subring K} {h b n : K}
    {M M' P u v u' B B' : Matrix (Fin N) (Fin N) K} {g d : Fin N → K} (hh : Small R h) (hn : n ∈ R) (hn₀ : n ≠ 0) (hb : b ∈ R)
    (huv : u * v = 1) (hP : n • P = u * Matrix.diagonal g * u') (hg : ∀ j, g j ≠ 0 ∧ b / g j ∈ R)
    (hB : B.BlockTriangular id) (hB' : B'.BlockTriangular id) (hM : Fr R (u' * M)) (hM' : Fr R (v * M'))
    (h₁ : Fr R (Matrix.diagonal g * (u' * M) * B)) (h₂ : Fr R (Matrix.diagonal (fun _ => n) * (v * M') * B'))
    (hT : TriMod R (h * b) (M'⁻¹ * P * M) d) (i : Fin N) :
    d i * B i i / B' i i ≠ 0 ∧ d i * B i i / B' i i ∈ R ∧ (d i * B i i / B' i i)⁻¹ ∈ R := by sorry
