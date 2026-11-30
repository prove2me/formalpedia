-- Prove2me | Theorems.hex_c3.hex_dc.Thm_GlobalTheory_CompanionTheory_SW_RmulPF_map_eq_of_conj
-- name    : GlobalTheory.CompanionTheory.SW.RmulPF.map_eq_of_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:15:18.978462+00:00
-- url     : https://prove2.me/theorems/c3dce5f1-7cec-5ffe-8bc4-6fc3459db0b8
-- title:
--   Rmul PF: map eq of conj
-- statement:
--   The Rmul PF construction uses the map eq of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L15-L31

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_5a.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RightMultiplicationEulerProduct
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RmulPF
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix

theorem GlobalTheory.CompanionTheory.SW.RmulPF.map_eq_of_conj {W V : Type} [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [MeasurableSpace W] [BorelSpace W] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [MeasurableSpace V] [BorelSpace V] (e : W ≃+ V) (he : Continuous e) (hs : Continuous e.symm)
    (T : W → W) (B : V → V) (hB : Continuous B) (hc : ∀ x, e (T x) = B (e x)) (c : ℝ≥0)
    (H : ∀ ν : Measure V, ν.IsAddHaarMeasure → ν.map B = c • ν)
    (μ : Measure W) (hμ : μ.IsAddHaarMeasure) : μ.map T = c • μ := by sorry
