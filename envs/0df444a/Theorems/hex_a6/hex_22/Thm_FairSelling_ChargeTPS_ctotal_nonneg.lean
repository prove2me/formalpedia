-- Prove2me | Theorems.hex_a6.hex_22.Thm_FairSelling_ChargeTPS_ctotal_nonneg
-- name    : FairSelling.ChargeTPS.ctotal_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:41:27.896488+00:00
-- url     : https://prove2.me/theorems/a622d101-5ffa-499a-a503-26082719445d
-- title:
--   Charge TPS: ctotal nonneg
-- statement:
--   The Charge TPS construction uses the ctotal nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxCharge.lean#L356-L358
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxCharge.lean#L356-L358

import Mathlib
import Definitions.hex_a9.hex_cb.Def_RequestProject_Selling
import Definitions.hex_64.hex_c0.Def_RequestProject_EpsEnvy
import Definitions.hex_16.hex_c1.Def_RequestProject_LemmaEleven
import Definitions.hex_65.hex_44.Def_RequestProject_TPSApprox
import Definitions.hex_b4.hex_8e.Def_RequestProject_TPSCompute
import Definitions.hex_f6.hex_f1.Def_RequestProject_TPSSefxGeneral
import Definitions.hex_9f.hex_50.Def_RequestProject_TPSSefxCharge
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)

theorem FairSelling.ChargeTPS.ctotal_nonneg (hn : 0 < n) (heps : 0 ≤ eps) (hp : ∀ g, 0 ≤ p g) {s : CStage G n}
    (hs : s.Good v p eps) : 0 ≤ s.total v p := by sorry
