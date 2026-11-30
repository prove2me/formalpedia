-- Prove2me | Theorems.hex_cf.hex_5b.Thm_LateralTheory_DivDb_KeyPf_sum_mul_p
-- name    : LateralTheory.DivDb.KeyPf.sum_mul_p
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:50:02.85401+00:00
-- url     : https://prove2.me/theorems/cf5bb99f-aee0-5b51-87b9-986ed9f97d82
-- title:
--   Key Pf: sum mul p
-- statement:
--   The Key Pf construction uses the sum mul p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SumMulSum.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/SumMulSum.lean#L9-L14

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_1e.hex_df.Def_Development_EtaleCohomology_DivisorCycles_SumMulSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.KeyPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.KeyPf.sum_mul_p {p : Fin n → Mat C N} (hS : Sys p) (d : Fin n → C) (k : Fin n) :
    (∑ j, d j • p j) * p k = d k • p k := by sorry
