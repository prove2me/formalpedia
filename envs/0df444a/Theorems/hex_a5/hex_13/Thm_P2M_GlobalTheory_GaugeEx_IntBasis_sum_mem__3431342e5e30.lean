-- Prove2me | Theorems.hex_a5.hex_13.Thm_P2M_GlobalTheory_GaugeEx_IntBasis_sum_mem__3431342e5e30
-- name    : P2M_GlobalTheory_GaugeEx_IntBasis_sum_mem__3431342e5e30
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:24:40.459955+00:00
-- url     : https://prove2.me/theorems/a513cd00-02ac-5d5c-bfe9-932058d02a34
-- title:
--   P2 M Global Theory Gauge Ex Int Basis sum mem  3431342e5e30: P2 M Global Theory Gauge Ex Int Basis sum mem  3431342e5e30
-- statement:
--   The P2 M Global Theory Gauge Ex Int Basis sum mem  3431342e5e30 construction uses the P2 M Global Theory Gauge Ex Int Basis sum mem  3431342e5e30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralPointsFinitePlaceTensorProperties.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralPointsFinitePlaceTensorProperties.lean#L68-L74

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.IntBasis
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
open NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct NNReal ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))

theorem P2M_GlobalTheory_GaugeEx_IntBasis_sum_mem__3431342e5e30 {ι : Type} (s : Finset ι)
    (f : ι → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E) (hf : ∀ i ∈ s, f i ∈ _root_.GlobalTheory.GaugeEx.intV b v) :
    ∑ i ∈ s, f i ∈ _root_.GlobalTheory.GaugeEx.intV b v := by sorry

alias «GlobalTheory».«GaugeEx».«IntBasis».«sum_mem'» := P2M_GlobalTheory_GaugeEx_IntBasis_sum_mem__3431342e5e30
