-- Prove2me | Theorems.hex_5d.hex_f6.Thm_GlobalTheory_CpAlgEmb_denseRange_of_isAlgClosed
-- name    : GlobalTheory.CpAlgEmb.denseRange_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:28:33.58739+00:00
-- url     : https://prove2.me/theorems/5df6bdb4-2cc5-51c4-80df-056f099590f7
-- title:
--   Cp Alg Emb: dense Range of is Alg Closed
-- statement:
--   The Cp Alg Emb construction uses the dense Range of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingsSameNormConjugate.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicEmbeddingsSameNormConjugate.lean#L11-L45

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

theorem GlobalTheory.CpAlgEmb.denseRange_of_isAlgClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω] (j : Ω →+* ℂ_[p]) :
    DenseRange j := by sorry
