-- Prove2me | Theorems.hex_d1.hex_4a.Thm_GlobalTheory_TypeSum_CasBasis_re_trace_kB_mul_pB
-- name    : GlobalTheory.TypeSum.CasBasis.re_trace_kB_mul_pB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:52.070044+00:00
-- url     : https://prove2.me/theorems/d14a98dd-a676-5afe-8b8c-2e4c5b5d0cb1
-- title:
--   Cas Basis: re trace k B mul p B
-- statement:
--   The Cas Basis construction uses the re trace k B mul p B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L50-L61

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis

theorem GlobalTheory.TypeSum.CasBasis.re_trace_kB_mul_pB : ∀ (n : ℕ) (ε : Fin n → Bool) (i : Fin (kList ε).length) (b : Fin (pList ε).length),
    (trace (kB ε i * pB ε b)).re = 0 := by sorry
