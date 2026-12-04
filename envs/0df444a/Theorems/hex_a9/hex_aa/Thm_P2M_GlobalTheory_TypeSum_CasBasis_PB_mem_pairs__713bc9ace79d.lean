-- Prove2me | Theorems.hex_a9.hex_aa.Thm_P2M_GlobalTheory_TypeSum_CasBasis_PB_mem_pairs__713bc9ace79d
-- name    : P2M_GlobalTheory_TypeSum_CasBasis_PB_mem_pairs__713bc9ace79d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:31.678271+00:00
-- url     : https://prove2.me/theorems/a9aa392a-c01a-58f6-8f3c-b6669eaf4d0d
-- title:
--   P2 M Global Theory Type Sum Cas Basis PB mem pairs  713bc9ace79d: P2 M Global Theory Type Sum Cas Basis PB mem pairs  713bc9ace79d
-- statement:
--   The P2 M Global Theory Type Sum Cas Basis PB mem pairs  713bc9ace79d construction uses the P2 M Global Theory Type Sum Cas Basis PB mem pairs  713bc9ace79d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L35-L37

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}

theorem P2M_GlobalTheory_TypeSum_CasBasis_PB_mem_pairs__713bc9ace79d {ε : Fin n → Bool} {p : Fin n × Fin n} (h : p ∈ pairs ε false) : p.1 < p.2 := by sorry

alias «GlobalTheory».«TypeSum».«CasBasis».«PB».«mem_pairs'» := P2M_GlobalTheory_TypeSum_CasBasis_PB_mem_pairs__713bc9ace79d
