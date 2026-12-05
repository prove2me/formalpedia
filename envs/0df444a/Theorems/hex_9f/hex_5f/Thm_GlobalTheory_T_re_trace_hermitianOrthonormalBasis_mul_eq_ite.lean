-- Prove2me | Theorems.hex_9f.hex_5f.Thm_GlobalTheory_T_re_trace_hermitianOrthonormalBasis_mul_eq_ite
-- name    : GlobalTheory.T.re_trace_hermitianOrthonormalBasis_mul_eq_ite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:35:26.651844+00:00
-- url     : https://prove2.me/theorems/9f5ff9ed-c5f3-512e-907e-c25869ada414
-- title:
--   T: re trace hermitian Orthonormal Basis mul eq ite
-- statement:
--   The T construction uses the re trace hermitian Orthonormal Basis mul eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_98.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.re_trace_hermitianOrthonormalBasis_mul_eq_ite : ∀ (n : ℕ) (ε : Fin n → Bool) (a b : Fin (pList ε).length), (trace (pB ε a * pB ε b)).re = if a = b then 1 else 0 := by sorry
