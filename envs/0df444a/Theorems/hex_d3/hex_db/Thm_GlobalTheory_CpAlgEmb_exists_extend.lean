-- Prove2me | Theorems.hex_d3.hex_db.Thm_GlobalTheory_CpAlgEmb_exists_extend
-- name    : GlobalTheory.CpAlgEmb.exists_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:29:56.465866+00:00
-- url     : https://prove2.me/theorems/d3dbcc4d-2ff9-43fa-9cf1-8f5df697b054
-- title:
--   Cp Alg Emb: exists extend
-- statement:
--   The Cp Alg Emb construction uses the exists extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingsSameNormConjugate.lean#L47-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingsSameNormConjugate.lean#L47-L62

import Mathlib
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CpAlgEmb
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CpAlgEmb.exists_extend {Ω : Type} [Field Ω] (j j' : Ω →+* ℂ_[p]) (hd : DenseRange j)
    (h : ∀ x, ‖j' x‖ = ‖j x‖) :
    ∃ t : ℂ_[p] →+* ℂ_[p], Continuous t ∧ (∀ z, ‖t z‖ = ‖z‖) ∧ ∀ x, t (j x) = j' x := by sorry
