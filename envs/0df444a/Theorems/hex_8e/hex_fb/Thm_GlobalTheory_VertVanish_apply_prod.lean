-- Prove2me | Theorems.hex_8e.hex_fb.Thm_GlobalTheory_VertVanish_apply_prod
-- name    : GlobalTheory.VertVanish.apply_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:22:39.724612+00:00
-- url     : https://prove2.me/theorems/8efb971e-3f88-5cd6-b7af-a7f1ca0ffeb4
-- title:
--   Vert Vanish: apply prod
-- statement:
--   The Vert Vanish construction uses the apply prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeAndIsPrincipalPol.lean#L74-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeAndIsPrincipalPol.lean#L74-L97

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIso
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRochHomDualAverageStatement
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUniqueStatement
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleSectionsAvoidClosedPoints
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHolds
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_bf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperRelAmpleKTrivOfPull
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperOfAbelianEverywhere
import Definitions.hex_6c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleCanonicalTrivialLocal
import Definitions.hex_92.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorAmpleCriterion
import Definitions.hex_29.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTrivialTorusAbelianLocus
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_67.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndIsPrincipalPol
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertVanish
variable {G : Type*} [AddCommGroup G]
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.VertVanish.apply_prod {D : ℕ} {φ : G → ℤ} (h : DiffVanish (D + 1) φ) (c : ι → G) (t : ℝ)
    (Φ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ)
    (hΦ : ∀ n : ι → ℤ, Φ (lin (fun i => (n i : ℝ)) ^ D) = multiDiff (fun _ : Fin D => ∑ i, n i • c i) φ 0 * t)
    (m : Fin D → ι → ℤ) : Φ (∏ j, linHom ι (m j)) = h.form (fun j => combHom c (m j)) * t := by sorry
