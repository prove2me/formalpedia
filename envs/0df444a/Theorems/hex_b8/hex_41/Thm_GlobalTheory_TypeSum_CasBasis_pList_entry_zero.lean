-- Prove2me | Theorems.hex_b8.hex_41.Thm_GlobalTheory_TypeSum_CasBasis_pList_entry_zero
-- name    : GlobalTheory.TypeSum.CasBasis.pList_entry_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:22.233072+00:00
-- url     : https://prove2.me/theorems/b841e608-74af-58fc-9fd9-e317d2f71fb7
-- title:
--   Cas Basis: p List entry zero
-- statement:
--   The Cas Basis construction uses the p List entry zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L34-L48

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

theorem GlobalTheory.TypeSum.CasBasis.pList_entry_zero {n : ℕ} {ε : Fin n → Bool} {Y : Mx n} (hY : Y ∈ pList ε) {a b : Fin n}
    (hab : ε a = ε b) : Y a b = 0 := by sorry
