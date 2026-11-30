-- Prove2me | Theorems.hex_84.hex_8e.Thm_NUS_DepartingSystem_promoted_unitGraph_neighbor_at
-- name    : NUS.DepartingSystem.promoted_unitGraph_neighbor_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:19:42.759191+00:00
-- url     : https://prove2.me/theorems/848e5110-1e50-4012-a5ef-e5c9085c8892
-- title:
--   Departing System: promoted unit Graph neighbor at
-- statement:
--   A promoted bounded unit row with coefficient one at `i` produces an edge incident
--   with `i` in the promoted unit graph.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2327-L2339
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L2327-L2339

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.DepartingSystem.promoted_unitGraph_neighbor_at {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V) (T : Finset V)
    (i : {v : V // v ∉ T})
    (hu : IsUnitRelation (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)))
    (hi : (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e))
      (Sum.inr i) = 1) :
    ∃ y, ((st.promote T).unitGraph (8 * M)).Adj (some i) y := by sorry
