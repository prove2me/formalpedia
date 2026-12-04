-- Prove2me | Theorems.hex_96.hex_f8.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_AvgInf_measurable_fibre_lintegral
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.AvgInf.measurable_fibre_lintegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:51:28.582697+00:00
-- url     : https://prove2.me/theorems/96f886ff-57f4-5dda-8ee2-e64cb2e6a143
-- title:
--   Avg Inf: measurable fibre lintegral
-- statement:
--   The Avg Inf construction uses the measurable fibre lintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanGramFibreMeasureExists.lean#L27-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanGramFibreMeasureExists.lean#L27-L96

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureFormulaStatement
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_ff.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensTop
import Definitions.hex_ef.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureExists
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.AvgInf
variable {V R : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R]

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.AvgInf.measurable_fibre_lintegral [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
    {μ : Measure V} {ν : Measure R} {q : V → R} {m : R → Measure V} {U : Set V} {B : Set R} (hU : IsOpen U)
    (hB : IsOpen B) (hf : IsFibreFamily μ q id U ν B m) {h : V → ℝ} (hc : Continuous h) (h0 : ∀ X, 0 ≤ h X) :
    Measurable (B.indicator fun s => ∫⁻ X, ENNReal.ofReal (h X) ∂(m s)) := by sorry
