-- Prove2me | Theorems.hex_9e.hex_f8.Thm_GlobalTheory_CompanionTheory_MajHeight_adelicNorm_ratVec_le
-- name    : GlobalTheory.CompanionTheory.MajHeight.adelicNorm_ratVec_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:41.323785+00:00
-- url     : https://prove2.me/theorems/9ef8bcb5-0156-5a17-ab5b-a4b074db961e
-- title:
--   Maj Height: adelic Norm rat Vec le
-- statement:
--   The Maj Height construction uses the adelic Norm rat Vec le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBound.lean#L58-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicNormRatVectorBound.lean#L58-L88

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_f9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeight

theorem GlobalTheory.CompanionTheory.MajHeight.adelicNorm_ratVec_le : ∀ M : ℕ, 0 < M → ∀ z : Fin 3 → ℚ,
    (∀ i, ∃ k : ℤ, (M : ℚ) * z i = k) →
    Reduction.adelicNorm (Reduction.ratVec z : Fin 3 → 𝔸[ℚ]) ≤ M * ∑ i, |((z i : ℚ) : ℝ)| := by sorry
