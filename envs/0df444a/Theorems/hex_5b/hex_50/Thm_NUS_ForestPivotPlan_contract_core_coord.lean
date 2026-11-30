-- Prove2me | Theorems.hex_5b.hex_50.Thm_NUS_ForestPivotPlan_contract_core_coord
-- name    : NUS.ForestPivotPlan.contract_core_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:23.980288+00:00
-- url     : https://prove2.me/theorems/5b5056ac-0fc1-457d-900f-384d631317d1
-- title:
--   Forest Pivot Plan: contract core coord
-- statement:
--   Core coordinates after simultaneous contraction are obtained by applying the
--   forest substitution to the old quotient coordinates.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3516-L3522
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3516-L3522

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

theorem NUS.ForestPivotPlan.contract_core_coord (plan : ForestPivotPlan st R) (a : Fin n) (c : C) :
    (plan.contract).basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c) =
      st.basis.repr (Submodule.Quotient.mk (Pi.single a 1)) (Sum.inl c) +
        ∑ v : V, st.basis.repr (Submodule.Quotient.mk (Pi.single a 1))
          (Sum.inr v) * plan.coreImage v c := by sorry
