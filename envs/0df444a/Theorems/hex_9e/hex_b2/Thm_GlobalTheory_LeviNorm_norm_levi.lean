-- Prove2me | Theorems.hex_9e.hex_b2.Thm_GlobalTheory_LeviNorm_norm_levi
-- name    : GlobalTheory.LeviNorm.norm_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:22.859615+00:00
-- url     : https://prove2.me/theorems/9eb2e420-6e69-5e97-9394-8d9c8176b8c1
-- title:
--   Levi Norm: norm levi
-- statement:
--   The Levi Norm construction uses the norm levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviElementScalesRestrictionNormSqAbsDet.lean#L38-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviElementScalesRestrictionNormSqAbsDet.lean#L38-L103

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PhaseApply
import Definitions.hex_43.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsotropicDualFrameOfSplitEmbedding
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_bc.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelParsevalThetaInnerProductStatement
import Definitions.hex_6c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConstSqNormTwoHaarFundamentalDomainsStatement
import Definitions.hex_89.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionPeriodicNormFiniteSqIntegralStatement
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHalfIsotropicPartsAddSelfEqTraceStatement
import Definitions.hex_0d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedNormSqFourierEqIsotropicMatrixCoeffStatement
import Definitions.hex_c8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionIsotropicPartHomOfFrameMulStatement
import Definitions.hex_bd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumTransportsHeisenbergMatrixCoeffsStatement
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorIdeleAbsDetUnitaryAdelicEqOneStatement
import Definitions.hex_fc.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviPhaseChangeOfVariablesStatement
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfLeviPhaseCharacterIntegralsEqStatement
import Definitions.hex_73.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviElementScalesRestrictionNormSqAbsDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LeviNorm
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.LeviNorm.norm_levi : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.IsIsoSplit V V' C B → ∀ (ψ : AddChar (AF D.host.F) ℂ) (χS χT : (AE D)ˣ →* Circle) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsWeilDatumO ψ V W χS χT ω → ∀ (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r)), IsCovolOne (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.ratMx D W.rank r) μ 𝓨 → ∀ (μ' : Measure (WO V' W)) (𝓕' : Set (WO V' W)), μ'.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V') 𝓕' μ' → ∀ (a : GL (Fin r) (AE D)) (g' : GA D V') (m : GA D V), HMul.hMul (Formalism.L2.Theta.mt V m) (C.map (incA D)) = HMul.hMul (C.map (incA D)) a.val → HMul.hMul (Formalism.L2.Theta.mt V m) (B.map (incA D)) = HMul.hMul (B.map (incA D)) (Formalism.L2.Theta.mt V' g') → ∀ (h : GA D W) (f : WO V W → ℂ), IsThetaFunO ψ V W f → ∫⁻ x in 𝓕', ‖GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 (ω (m, h) f) x‖ₑ ^ 2 ∂μ' = (GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ENNReal) ^ W.rank * ∫⁻ x in 𝓕', ‖GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 f x‖ₑ ^ 2 ∂μ' := by sorry
