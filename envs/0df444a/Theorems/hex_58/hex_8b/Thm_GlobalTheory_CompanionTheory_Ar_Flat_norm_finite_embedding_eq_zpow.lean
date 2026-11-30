-- Prove2me | Theorems.hex_58.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_norm_finite_embedding_eq_zpow
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.norm_finite_embedding_eq_zpow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:05:22.264144+00:00
-- url     : https://prove2.me/theorems/588b392d-01ca-472a-a156-46b5eea0f323
-- title:
--   Flat: norm finite embedding eq zpow
-- statement:
--   The Flat construction uses the norm finite embedding eq zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProdNormEmbeddingsEqAbsNorm.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProdNormEmbeddingsEqAbsNorm.lean#L13-L20

import Mathlib
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.norm_finite_embedding_eq_zpow (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (α : F) (k : ℤ)
    (h : v.valuation F α = WithZero.exp (-k)) :
    ‖FinitePlace.embedding v α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by sorry
