-- Prove2me | Theorems.hex_8c.hex_d0.Thm_GlobalTheory_LatChain_powerSum_two_eq
-- name    : GlobalTheory.LatChain.powerSum_two_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:46:26.024059+00:00
-- url     : https://prove2.me/theorems/8cd0f24f-5d55-5781-8b2e-fde07c5c7913
-- title:
--   Lat Chain: power Sum two eq
-- statement:
--   The Lat Chain construction uses the power Sum two eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedMetricArithmeticFunctionShift.lean#L402-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedMetricArithmeticFunctionShift.lean#L402-L455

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
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.LatChain.powerSum_two_eq : Hypotheses2 → GlobalTheory.Published.RegularAlteration → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : TrueGeo.Model Y) (ι : Type) [Fintype ι] (A : ι → Adl (cxSt F) Y) (L : ι → HermLB M.p) (m : ℕ+) (Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ), (∀ i, (A i).Induced M (L i) m 0) → (haveI := M.ar.isIntegral; IsArFun L Y.dim Ψ) → ∀ (N : ℕ) (s s' : Fin N → ι), (∀ a, A (s' a) = { A (s a) with lg := (A (s' a)).lg }) → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ∃ n : ℕ, n ≠ 0 ∧ ∀ k : ℕ, RelFlag (fun a => A (s a)) (fun a => A (s' a)) p n k) → (∀ a v e y, resP v ∉ S → (A (s a)).lg v e y = (A (s' a)).lg v e y) → ∀ g : MvPolynomial ι ℝ, Ψ ((∑ a, X (s a) ^ 2 - ∑ a, X (s' a) ^ 2) * g) = 0 := by sorry
