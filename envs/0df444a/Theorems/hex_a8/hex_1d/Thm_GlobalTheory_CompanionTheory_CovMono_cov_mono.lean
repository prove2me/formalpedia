-- Prove2me | Theorems.hex_a8.hex_1d.Thm_GlobalTheory_CompanionTheory_CovMono_cov_mono
-- name    : GlobalTheory.CompanionTheory.CovMono.cov_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:45.064609+00:00
-- url     : https://prove2.me/theorems/a81d0079-7239-5c06-a64d-e5da60bebb83
-- title:
--   Cov Mono: cov mono
-- statement:
--   The Cov Mono construction uses the cov mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovOfAlgHom.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovOfAlgHom.lean#L37-L39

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

theorem GlobalTheory.CompanionTheory.CovMono.cov_mono : ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (r : ℕ → A), Cov p r A ∧ ∀ (B : Type) [CommRing B] [Algebra A B] (B₁ : Type) [CommRing B₁] [Algebra A B₁] (φ : B →ₐ[A] B₁), Cov p r B₁ → Cov p r B := by sorry
