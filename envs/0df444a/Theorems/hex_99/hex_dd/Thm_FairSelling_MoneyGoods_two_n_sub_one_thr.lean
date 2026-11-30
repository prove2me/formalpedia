-- Prove2me | Theorems.hex_99.hex_dd.Thm_FairSelling_MoneyGoods_two_n_sub_one_thr
-- name    : FairSelling.MoneyGoods.two_n_sub_one_thr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:57:02.830406+00:00
-- url     : https://prove2.me/theorems/99ddbf05-218d-48e2-9aed-d1ca3af99067
-- title:
--   Money Goods: two n sub one thr
-- statement:
--   The Money Goods construction uses the two n sub one thr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxMoney.lean#L152-L157
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxMoney.lean#L152-L157

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_4b.hex_5c.Def_RequestProject_TPSSefx
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
import Definitions.hex_5b.hex_c9.Def_RequestProject_TPSSefxMoney
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.MoneyGoods
open GeneralTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
omit [DecidableEq G]

theorem FairSelling.MoneyGoods.two_n_sub_one_thr (v : Fin n → G → ℝ) (p : G → ℝ) (hn : 0 < n) (j : Fin n) :
    (2 * (n : ℝ) - 1) * thr v p j = (n : ℝ) * TPS n (v j) p := by sorry
