-- Prove2me | Theorems.hex_6d.hex_dd.Thm_GlobalTheory_CompanionTheory_SecInf_exists_quadratic_section
-- name    : GlobalTheory.CompanionTheory.SecInf.exists_quadratic_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:21:49.368625+00:00
-- url     : https://prove2.me/theorems/6dddba05-2c98-52ce-ae45-d6d14ff69834
-- title:
--   Sec Inf: exists quadratic section
-- statement:
--   The Sec Inf construction uses the exists quadratic section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSection.lean#L15-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSection.lean#L15-L67

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRealCoords
import Definitions.hex_da.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousBiadditiveBounded
import Definitions.hex_10.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnRingInverseOfIsOpenEmbeddingUnits
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_20.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecInf

theorem GlobalTheory.CompanionTheory.SecInf.exists_quadratic_section {N : ℕ} (q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ))
    (h1 : ∀ u u' v, q (u + u') v = q u v + q u' v) (h2 : ∀ u v v', q u (v + v') = q u v + q u v')
    (hc : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) => q p.1 p.2)) (a : Fin N → ℝ) :
    ∃ (T : Set (Fin N → ℝ)) (ψ : (Fin N → ℝ) → (Fin N → ℝ)), IsOpen T ∧ a ∈ T ∧ ContinuousOn ψ T ∧
      ∀ s ∈ T, a + ψ s + q (ψ s) (ψ s) = s := by sorry
