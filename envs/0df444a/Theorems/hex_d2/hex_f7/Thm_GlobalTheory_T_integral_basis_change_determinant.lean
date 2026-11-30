-- Prove2me | Theorems.hex_d2.hex_f7.Thm_GlobalTheory_T_integral_basis_change_determinant
-- name    : GlobalTheory.T.integral_basis_change_determinant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T12:33:51.976564+00:00
-- url     : https://prove2.me/theorems/d2f79ff5-00b5-4280-b89e-b9db1c10e156
-- title:
--   T: integral basis change determinant
-- statement:
--   The T construction uses the integral basis change determinant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralBasisChangeDeterminantStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralBasisChangeDeterminantStatement.lean#L5-L6

import Mathlib
import Definitions.hex_07.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBasisChangeDeterminant
import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBasisChangeDeterminantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_basis_change_determinant : ∀ (O k V K : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field k] [Algebra O k] [IsFractionRing O k] [CommRing V] [Field K] [Algebra V K] [IsFractionRing V K] (f : O →+* V) (em : k →+* K), (∀ a, algebraMap V K (f a) = em (algebraMap O k a)) → ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) k) (M : Matrix (Fin m) (Fin m) k) (C : Matrix (Fin m) (Fin m) K), (∀ c, Matrix.vecMul c P = 0 → c = 0) → M.det ≠ 0 → (∀ c : Fin m → k, (∃ a : Fin n → O, Matrix.vecMul c P = fun j => algebraMap O k (a j)) ↔ ∃ b : Fin m → O, c = Matrix.vecMul (fun i => algebraMap O k (b i)) M) → (∀ c : Fin m → K, (∃ a : Fin n → V, Matrix.vecMul c (P.map em) = fun j => algebraMap V K (a j)) ↔ ∃ b : Fin m → V, c = Matrix.vecMul (fun i => algebraMap V K (b i)) C) → ∃ u : Vˣ, C.det = algebraMap V K u * em M.det := by sorry
