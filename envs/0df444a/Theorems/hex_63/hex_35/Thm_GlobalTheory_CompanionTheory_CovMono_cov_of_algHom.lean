-- Prove2me | Theorems.hex_63.hex_35.Thm_GlobalTheory_CompanionTheory_CovMono_cov_of_algHom
-- name    : GlobalTheory.CompanionTheory.CovMono.cov_of_algHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:30.169133+00:00
-- url     : https://prove2.me/theorems/633575a4-a83f-5ff2-8a9d-2c9b1331368d
-- title:
--   Cov Mono: cov of alg Hom
-- statement:
--   The Cov Mono construction uses the cov of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovOfAlgHom.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovOfAlgHom.lean#L22-L35

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_32.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovOfAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CovMono

theorem GlobalTheory.CompanionTheory.CovMono.cov_of_algHom (p : ℕ) (A : Type) [CommRing A] (r : ℕ → A)
    (B : Type) [CommRing B] [Algebra A B] (B₁ : Type) [CommRing B₁] [Algebra A B₁]
    (φ : B →ₐ[A] B₁) (h : Cov p r B₁) : Cov p r B := by sorry
