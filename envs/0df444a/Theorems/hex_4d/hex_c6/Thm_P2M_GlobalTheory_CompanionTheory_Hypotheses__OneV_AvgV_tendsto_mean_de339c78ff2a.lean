-- Prove2me | Theorems.hex_4d.hex_c6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_AvgV_tendsto_mean_de339c78ff2a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_AvgV_tendsto_mean_de339c78ff2a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:45:36.831459+00:00
-- url     : https://prove2.me/theorems/4dc66f2b-118c-5f6c-8a35-47a4575b4124
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Avg V tendsto mean de339c78ff2a: P2 M Global Theory Companion Theory Hypotheses  One V Avg V tendsto mean de339c78ff2a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Avg V tendsto mean de339c78ff2a construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Avg V tendsto mean de339c78ff2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FibreMassEq.lean#L46-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FibreMassEq.lean#L46-L94

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_48.hex_0e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContinuousHermScal
import Definitions.hex_1a.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarMeasureNonunitsNull
import Definitions.hex_ce.hex_b3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsFibreFamilyLength
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.AvgV

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_AvgV_tendsto_mean_de339c78ff2a {R : Type} [TopologicalSpace R] [MeasurableSpace R] (ν : Measure R) (G : R → ℝ≥0∞) (c : R)
    (hG : ContinuousAt (fun s => (G s).toReal) c) (hfin : ∀ᶠ s in nhds c, G s ≠ ⊤) (S : ℕ → Set R)
    (hS : ∀ k, MeasurableSet (S k)) (hl : Filter.Tendsto S Filter.atTop (nhds c).smallSets)
    (hpos : ∀ k, ν (S k) ≠ 0) (htop : ∀ k, ν (S k) ≠ ⊤) :
    Filter.Tendsto (fun k => (∫⁻ s in S k, G s ∂ν).toReal / (ν (S k)).toReal) Filter.atTop
      (nhds (G c).toReal) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«AvgV».«tendsto_mean» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_AvgV_tendsto_mean_de339c78ff2a
