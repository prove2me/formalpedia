-- Prove2me | Theorems.hex_a7.hex_7c.Thm_NUS_ForestPivotPlan_contract_coreBound
-- name    : NUS.ForestPivotPlan.contract_coreBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:18.661333+00:00
-- url     : https://prove2.me/theorems/a77c7d79-d62c-512d-9bb3-a34a65faacc0
-- title:
--   Forest Pivot Plan: contract core Bound
-- statement:
--   Simultaneous radius-three contraction preserves the core invariant, increasing
--   its bound by at most three times the selected-row bound.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3526-L3574
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3526-L3574

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}

theorem NUS.ForestPivotPlan.contract_coreBound (plan : ForestPivotPlan st R) {M : ℤ}
    (hM : st.CoreBound M) (hR : 0 ≤ R) :
    plan.contract.CoreBound (M + 3 * R) := by sorry
