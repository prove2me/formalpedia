-- Prove2me | Theorems.hex_62.hex_d7.Thm_GlobalTheory_T_finrank_quot_one_sub_idempotent_eq_mul
-- name    : GlobalTheory.T.finrank_quot_one_sub_idempotent_eq_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:02:13.644466+00:00
-- url     : https://prove2.me/theorems/62d77885-99ea-5744-ae86-c253ef98993b
-- title:
--   T: finrank quot one sub idempotent eq mul
-- statement:
--   The T construction uses the finrank quot one sub idempotent eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankQuotOneSubIdempotentEqMulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankQuotOneSubIdempotentEqMulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotOneSubIdempotentEqMul
import Mathlib
import Definitions.hex_f3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotOneSubIdempotentEqMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
universe u
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_quot_one_sub_idempotent_eq_mul : ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] [FiniteDimensional k A] (φ : A →ₐ[k] k) (e : A), IsIdempotentElem e → φ e = 1 → (∀ a, φ a = 0 → IsNilpotent (e * a)) → ∀ (H : Type u) [AddCommGroup H] [Module A H] [Module k H] [IsScalarTower k A H] [FiniteDimensional k H] [Module.Projective A H], Module.finrank k (H ⧸ (Ideal.span {1 - e} • ⊤ : Submodule A H)) = Module.finrank k (H ⧸ (RingHom.ker φ • ⊤ : Submodule A H)) * Module.finrank k (A ⧸ Ideal.span {1 - e}) := by sorry
