-- Prove2me | Theorems.hex_c6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_prod_norm_embeddings_eq_abs_norm
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.prod_norm_embeddings_eq_abs_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:56:02.27584+00:00
-- url     : https://prove2.me/theorems/c66b601e-66dc-4c6a-a0f3-e40f12a8a5c3
-- title:
--   Flat: prod norm embeddings eq abs norm
-- statement:
--   The Flat construction uses the prod norm embeddings eq abs norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProdNormEmbeddingsEqAbsNorm.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProdNormEmbeddingsEqAbsNorm.lean#L6-L11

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.prod_norm_embeddings_eq_abs_norm (F : Type) [Field F] [NumberField F] (α : F) :
    ∏ σ : F →+* ℂ, ‖σ α‖ = ((|Algebra.norm ℚ α| : ℚ) : ℝ) := by sorry
