-- Prove2me | Theorems.hex_8c.hex_95.Thm_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_tsupport_slice
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.tsupport_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:25.679737+00:00
-- url     : https://prove2.me/theorems/8c95067c-ab66-543e-ae4f-b3043ee61634
-- title:
--   Stage Abs: tsupport slice
-- statement:
--   The Stage Abs construction uses the tsupport slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L21-L24

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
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
variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V] {ψ : W × V → ℝ}

theorem GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.tsupport_slice (w : W) :
    tsupport (fun v => ψ (w, v)) ⊆ (fun v => (w, v)) ⁻¹' tsupport ψ := by sorry
