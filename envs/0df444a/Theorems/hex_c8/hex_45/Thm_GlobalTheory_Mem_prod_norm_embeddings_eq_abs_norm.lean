-- Prove2me | Theorems.hex_c8.hex_45.Thm_GlobalTheory_Mem_prod_norm_embeddings_eq_abs_norm
-- name    : GlobalTheory.Mem.prod_norm_embeddings_eq_abs_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:31:14.849876+00:00
-- url     : https://prove2.me/theorems/c84507b1-d818-56f5-8cdc-327f5dd5cbac
-- title:
--   Mem: prod norm embeddings eq abs norm
-- statement:
--   The Mem construction uses the prod norm embeddings eq abs norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdNormEmbeddingsEqAbsNorm.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdNormEmbeddingsEqAbsNorm.lean#L7-L15

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdNormEmbeddingsEqAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open GlobalTheory GlobalTheory.Mem

theorem GlobalTheory.Mem.prod_norm_embeddings_eq_abs_norm (E : Type) [Field E] [NumberField E] (γ : E) :
    ∏ φ : E →+* ℂ, ‖φ γ‖ = |((Algebra.norm ℚ γ : ℚ) : ℝ)| := by sorry
