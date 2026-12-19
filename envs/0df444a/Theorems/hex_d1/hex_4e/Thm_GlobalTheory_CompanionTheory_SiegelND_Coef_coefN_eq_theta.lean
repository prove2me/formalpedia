-- Prove2me | Theorems.hex_d1.hex_4e.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_coefN_eq_theta
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.coefN_eq_theta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:32:02.483425+00:00
-- url     : https://prove2.me/theorems/d14e2f04-8003-536e-a678-c0f7a4701f94
-- title:
--   Coef: coef N eq theta
-- statement:
--   The Coef construction uses the coef N eq theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/SiegelWeilHermitianFormula.lean#L303-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/SiegelWeilHermitianFormula.lean#L303-L336

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_dd.hex_15.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddRankOneBlock
import Definitions.hex_fa.hex_4f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsStandardLocalMeasures
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_cf.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfRankSmallOrZeroStatement
import Definitions.hex_a6.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilConvergentRangeStatement
import Definitions.hex_d8.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EulerFactorStandardMeasureIdentityStatement
import Definitions.hex_74.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductMeasureEventuallyStandardStatement
import Definitions.hex_69.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecompositionStatement
import Definitions.hex_3c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatIntegrableAdelicStatement
import Definitions.hex_5e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_SiegelWeilHermitianCoefficientStatement
import Definitions.hex_fc.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinUnfoldingIdentityStatement
import Definitions.hex_7f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilIntegralNormalisedStatement
import Definitions.hex_69.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureEulerProductStatement
import Definitions.hex_06.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibreMeasureUnramifiedStatement
import Definitions.hex_dd.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibreMeasureStandardVolumeStatement
import Definitions.hex_b3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureExistsStatement
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureFormulaStatement
import Definitions.hex_6c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramMatrixIntegralAlmostAllPlacesStatement
import Definitions.hex_c1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatFiniteSumOfProductsStatement
import Definitions.hex_bd.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSchwartzOrbitalIntegralStatement
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFourierCharacterOfMatrixStatement
import Definitions.hex_51.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_SiegelWeilHermitianFormula
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.coefN_eq_theta : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
  IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
  ∀ n : ℕ, 2 * n < M → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ →
  ∀ dx : Measure (Fin n → Fin M → AF F ⊗[F] E), SdW F E σ M J (AF F) ψ n dx →
  ∀ db : Measure (HermR (AF F) σ n), SdHerm F E σ (AF F) ψ n db →
  ∀ (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)),
    μ.IsHaarMeasure → IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 μ →
  ∀ Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ, GlobalTheory.Published.SiegelOneVector.IsSchwartzBruhat Φ →
  ∀ T : Matrix (Fin n) (Fin n) E, (∀ a b, σ (T b a) = T a b) → T.det ≠ 0 →
    coefN σ J ψ dx db Φ T = ∫ X, Φ X ∂(GlobalTheory.CompanionTheory.SW.thetaMeas σ J μ 𝓕 {X | HeckeCharacterZeroLocus.SiegelWeilU.gramE σ J X = T}) := by sorry
