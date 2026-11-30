-- Prove2me | Theorems.hex_53.hex_2a.Thm_GlobalTheory_GaugeEx_selfDual_comp_selfAdjoint
-- name    : GlobalTheory.GaugeEx.selfDual_comp_selfAdjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:52:18.75142+00:00
-- url     : https://prove2.me/theorems/532a9e1e-98e4-58df-8ae1-e97aadc194a3
-- title:
--   Gauge Ex: self Dual comp self Adjoint
-- statement:
--   The Gauge Ex construction uses the self Dual comp self Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SelfDualCompSelfAdjoint.lean#L9-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SelfDualCompSelfAdjoint.lean#L9-L49

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualCompSelfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx

theorem GlobalTheory.GaugeEx.selfDual_comp_selfAdjoint : ∀ (V : Type) [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (χ : V → V → ℂ) (T : V ≃ₜ V) (δ : ℝ≥0), δ ≠ 0 → μ = δ • μ.map T → (∀ x y, χ x (T y) = χ (T x) y) → SelfDual μ χ → SelfDual (NNReal.sqrt δ • μ) (fun x y => χ x (T y)) := by sorry
