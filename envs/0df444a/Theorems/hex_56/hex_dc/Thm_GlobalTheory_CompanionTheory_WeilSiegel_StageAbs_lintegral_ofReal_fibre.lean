-- Prove2me | Theorems.hex_56.hex_dc.Thm_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_lintegral_ofReal_fibre
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.lintegral_ofReal_fibre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:31:39.265497+00:00
-- url     : https://prove2.me/theorems/56dced7a-d381-5467-81d7-0274a0e5ed7e
-- title:
--   Stage Abs: lintegral of Real fibre
-- statement:
--   The Stage Abs construction uses the lintegral of Real fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L33-L41

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
open Set Filter
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (IsFibreFamily)

theorem GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.lintegral_ofReal_fibre {W V X Y : Type} [TopologicalSpace W] [TopologicalSpace V]
    [MeasurableSpace V] [TopologicalSpace X] [MeasurableSpace X] {μ : Measure V} {ν : Measure X}
    {f : V → Y} {ι : X → Y} {U : Set V} {fam : X → Measure V}
    (h : IsFibreFamily μ f ι U ν univ fam) {ψ : W × V → ℝ} (hc : Continuous ψ)
    (hs : HasCompactSupport ψ) (hU : ∀ p ∈ tsupport ψ, p.2 ∈ U) (h0 : ∀ p, 0 ≤ ψ p) (w : W) (b : X) :
    ∫⁻ v, ENNReal.ofReal (ψ (w, v)) ∂(fam b) = ENNReal.ofReal (∫ v, ψ (w, v) ∂(fam b)) := by sorry
