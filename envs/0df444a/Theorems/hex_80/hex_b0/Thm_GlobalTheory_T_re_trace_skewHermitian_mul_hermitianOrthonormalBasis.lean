-- Prove2me | Theorems.hex_80.hex_b0.Thm_GlobalTheory_T_re_trace_skewHermitian_mul_hermitianOrthonormalBasis
-- name    : GlobalTheory.T.re_trace_skewHermitian_mul_hermitianOrthonormalBasis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:35:34.384776+00:00
-- url     : https://prove2.me/theorems/80b0743f-49bd-50a4-b03f-9d9cd0e69986
-- title:
--   T: re trace skew Hermitian mul hermitian Orthonormal Basis
-- statement:
--   The T construction uses the re trace skew Hermitian mul hermitian Orthonormal Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasisStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasisStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasis
import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_3c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasisStatement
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

theorem GlobalTheory.T.re_trace_skewHermitian_mul_hermitianOrthonormalBasis : ∀ (n : ℕ) (ε : Fin n → Bool) (i : Fin (kList ε).length) (b : Fin (pList ε).length), (trace (kB ε i * pB ε b)).re = 0 := by sorry
