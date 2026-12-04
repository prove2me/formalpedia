-- Prove2me | Theorems.hex_bd.hex_12.Thm_GlobalTheory_CompanionTheory_EisRk1Bound_exists_summable_bound_tensor_cosetIndicator2
-- name    : GlobalTheory.CompanionTheory.EisRk1Bound.exists_summable_bound_tensor_cosetIndicator2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:58:13.186267+00:00
-- url     : https://prove2.me/theorems/bd12a6b3-deba-5a21-8d6c-8845a00ac1b0
-- title:
--   Eis Rk1 Bound: exists summable bound tensor coset Indicator2
-- statement:
--   The Eis Rk1 Bound construction uses the exists summable bound tensor coset Indicator2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorant.lean#L155-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzBruhatUniformSummableMajorant.lean#L155-L244

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRk1Bound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.EisRk1Bound.exists_summable_bound_tensor_cosetIndicator2 (φ : 𝓢(Fin 2 → mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : Fin 2 → 𝔸ᶠ[K]) {C : Set (GL (Fin 2) 𝔸[K])}
    (hC : IsCompact C) :
    ∃ u : (Fin 2 → K) → ℝ, Summable u ∧ ∀ h ∈ C, ∀ ξ : Fin 2 → K,
      ‖schwartzBruhatTensor2 φ (finiteTensor2 fun i ↦ cosetIndicator I (b i))
        ((fun i ↦ algebraMap K 𝔸[K] (ξ i)) ᵥ* (h : Matrix (Fin 2) (Fin 2) 𝔸[K]))‖ ≤ u ξ := by sorry
