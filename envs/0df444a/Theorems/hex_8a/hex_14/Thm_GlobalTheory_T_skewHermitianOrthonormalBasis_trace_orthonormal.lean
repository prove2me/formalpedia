-- Prove2me | Theorems.hex_8a.hex_14.Thm_GlobalTheory_T_skewHermitianOrthonormalBasis_trace_orthonormal
-- name    : GlobalTheory.T.skewHermitianOrthonormalBasis_trace_orthonormal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:34:56.552225+00:00
-- url     : https://prove2.me/theorems/8a142afc-33d4-525b-ac81-4b34c1c61436
-- title:
--   T: skew Hermitian Orthonormal Basis trace orthonormal
-- statement:
--   The T construction uses the skew Hermitian Orthonormal Basis trace orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/SkewHermitianOrthonormalBasisTraceOrthonormalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormal
import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_70.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormalStatement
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

theorem GlobalTheory.T.skewHermitianOrthonormalBasis_trace_orthonormal : ∀ (n : ℕ) (ε : Fin n → Bool) (i j : Fin (kList ε).length), (trace (kB ε i * kB ε j)).re = if i = j then -1 else 0 := by sorry
