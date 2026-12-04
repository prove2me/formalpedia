-- Prove2me | Theorems.hex_9c.hex_4c.Thm_GlobalTheory_GaugeEx_SelfDualAE_selfDual_of_lattice
-- name    : GlobalTheory.GaugeEx.SelfDualAE.selfDual_of_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T18:56:43.495416+00:00
-- url     : https://prove2.me/theorems/9c4cbba3-9214-5f04-80f2-8bbf046a14a7
-- title:
--   Self Dual AE: self Dual of lattice
-- statement:
--   The Self Dual AE construction uses the self Dual of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyNormalizedLocalHaarSelfDual.lean#L56-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EventuallyNormalizedLocalHaarSelfDual.lean#L56-L100

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_f9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacterStatement
import Definitions.hex_c3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlaceStatement
import Definitions.hex_9f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNormalizedLocalHaarSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.SelfDualAE

theorem GlobalTheory.GaugeEx.SelfDualAE.selfDual_of_lattice {V : Type} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] {μ₀ μ : Measure V} {χ : V → V → ℂ}
    (h₀ : SelfDual μ₀ χ) (hμ : μ.IsAddHaarMeasure) (L : AddSubgroup V)
    (hc : IsCompact (L : Set V)) (ho : IsOpen (L : Set V))
    (hadd : ∀ x x' y, χ (x + x') y = χ x y * χ x' y) (hz : ∀ y, χ y 0 = 1)
    (hL : ∀ y, (∀ x ∈ L, χ x y = 1) ↔ y ∈ L) (h1 : μ L = 1) : SelfDual μ χ := by sorry
