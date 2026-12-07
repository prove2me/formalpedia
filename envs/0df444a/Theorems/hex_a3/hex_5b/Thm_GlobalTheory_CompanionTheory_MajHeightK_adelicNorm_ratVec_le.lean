-- Prove2me | Theorems.hex_a3.hex_5b.Thm_GlobalTheory_CompanionTheory_MajHeightK_adelicNorm_ratVec_le
-- name    : GlobalTheory.CompanionTheory.MajHeightK.adelicNorm_ratVec_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:59.165485+00:00
-- url     : https://prove2.me/theorems/a35bd2dd-e015-53c4-8e86-cb7aa7c0d330
-- title:
--   Maj Height K: adelic Norm rat Vec le
-- statement:
--   The Maj Height K construction uses the adelic Norm rat Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImaginaryQuadraticAdelicNormBound.lean#L73-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImaginaryQuadraticAdelicNormBound.lean#L73-L105

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_df.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeightK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.MajHeightK.adelicNorm_ratVec_le : ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 → IsTotallyComplex K → ∀ (w : InfinitePlace K) (M : ℕ), 0 < M →
    ∀ z : Fin 3 → K, (∀ i, ∃ a : 𝓞 K, (a : K) = (M : K) * z i) →
    Reduction.adelicNorm (Reduction.ratVec z : Fin 3 → 𝔸[K]) ≤
      (M : ℝ) ^ 2 * (∑ i, w (z i)) ^ 2 := by sorry
