-- Prove2me | Theorems.hex_a0.hex_dd.Thm_GlobalTheory_GaugeEx_FibExist_exists_avg_const
-- name    : GlobalTheory.GaugeEx.FibExist.exists_avg_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:53:48.90074+00:00
-- url     : https://prove2.me/theorems/a0dd0114-9818-525f-8344-e113ac44dabb
-- title:
--   Fib Exist: exists avg const
-- statement:
--   The Fib Exist construction uses the exists avg const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L99-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFibreFamilyHermitianLengthInfiniteAdeles.lean#L99-L146

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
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
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibExist
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R]
variable {V : Type} [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul R V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
  [MeasurableSpace V] [BorelSpace V]
omit [IsTopologicalRing R] [LocallyCompactSpace R]

theorem GlobalTheory.GaugeEx.FibExist.exists_avg_const (ho : IsOpenUnits R) (μ : Measure V) [μ.IsAddHaarMeasure]
    (ν : Measure R) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    {S : Set R} (hS : IsCompact S) {s : R → R} (hsm : Measurable s)
    (hs : ContinuousOn s S) (hu : ∀ u ∈ S, IsUnit (s u)) {ψ : R → ℝ≥0} (hψ : Continuous ψ)
    (hψS : ∀ u, ψ u ≠ 0 → u ∈ S) (hψ1 : ∀ u, ψ u ≤ 1) (hψ0 : ψ 1 ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ φ : V → ℝ≥0∞, Measurable φ →
      ∫⁻ u, ψ u * ∫⁻ x, φ (s u • x) ∂μ ∂ν = C * ∫⁻ x, φ x ∂μ := by sorry
