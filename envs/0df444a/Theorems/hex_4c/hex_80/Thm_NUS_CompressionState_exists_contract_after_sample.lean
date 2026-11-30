-- Prove2me | Theorems.hex_4c.hex_80.Thm_NUS_CompressionState_exists_contract_after_sample
-- name    : NUS.CompressionState.exists_contract_after_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:44.474405+00:00
-- url     : https://prove2.me/theorems/4c80b22f-d026-4594-91ab-2a38fb10fc75
-- title:
--   Compression State: exists contract after sample
-- statement:
--   Contract a promoted state after a common sample has reduced the isolated count to
--   `m/8`.  The live count falls by `2/3` and the round core bound grows by at most `26`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3631-L3659
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3631-L3659

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.CompressionState.exists_contract_after_sample {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M)
    (T : Finset V)
    (hiso : 8 * ((st.promote T).isolatedLive (8 * M)).card ≤ Fintype.card V) :
    ∃ plan : ForestPivotPlan (st.promote T) (8 * M),
      3 * Fintype.card plan.Roots ≤ 2 * Fintype.card V ∧
      plan.contract.CoreBound (26 * M) := by sorry
