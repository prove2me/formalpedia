-- Prove2me | Theorems.hex_83.hex_c3.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_dom_generic
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.dom_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:18:07.816845+00:00
-- url     : https://prove2.me/theorems/83c314b4-5f8d-5e82-938e-32da42a6a4dd
-- title:
--   Avg Inf: dom generic
-- statement:
--   The Avg Inf construction uses the dom generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSiegelWeilMeasure.lean#L63-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSiegelWeilMeasure.lean#L63-L113

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_11.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightActionIdentities
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_b5.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexCoordinatesExistAtInfinityStatement
import Definitions.hex_cd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMapStatement
import Definitions.hex_ac.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowthStatement
import Definitions.hex_00.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDensityFromBoxVolumeGrowthStatement
import Definitions.hex_2e.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodSetCompactLinearlyIndependentStatement
import Definitions.hex_21.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCompactSetDensityBoundedStatement
import Definitions.hex_59.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnitsStatement
import Definitions.hex_4b.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanHermitianScalingByUnitsStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesArchimedeanHaarStatement
import Definitions.hex_61.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPushforwardHermitianMeasureStatement
import Definitions.hex_5f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzArchContinuousIntegrableStatement
import Definitions.hex_9c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenLE
import Definitions.hex_d7.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilMeasure
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.dom_generic {K W : Type} [CommRing K] [Fintype W] (κ : K ≃+* (W → ℂ)) {n M : ℕ} (hn : 0 < n) (hM : 2 * n < M)
    {H : Type} [MeasurableSpace H] [MeasurableSpace (Fin n → Fin M → K)] {μ : Measure (Fin n → Fin M → K)}
    {ν : Measure H} {q : (Fin n → Fin M → K) → H} {C₀ : ℝ≥0∞} (hC : C₀ ≠ ⊤)
    (hbox : ∀ r : Fin n → W → ℝ, (∀ a w, 0 < r a w) →
      DenLE μ ν q (boxK κ r) (C₀ * ∏ a, ∏ w, ENNReal.ofReal (r a w) ^ (2 * (M - n))))
    (hsh : ∀ (S : Set (Fin n → Fin M → K)) (C : ℝ≥0∞) (a : Fin n) (s : Fin n → K), s a = 0 →
      DenLE μ ν q S C → DenLE μ ν q (shearK a s '' S) C)
    (hq : Measurable q) (hbm : ∀ r : Fin n → W → ℝ, MeasurableSet (boxK (M := M) κ r))
    {φ : (Fin n → Fin M → K) → ℂ} {B : ℝ} (hB : ∀ X, ‖φ X‖ ≤ B)
    (hdec : ∀ k : ℕ, ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ X, X ∉ boxK κ (fun _ _ => R) → ‖φ X‖ ≤ C / R ^ k)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ R ε' : ℝ, 0 < ε' ∧ ∀ Y, MeasurableSet Y →
      ∫⁻ X in (goodK κ R ε')ᶜ ∩ q ⁻¹' Y, ‖φ X‖ₑ ∂μ ≤ ε * ν Y := by sorry
