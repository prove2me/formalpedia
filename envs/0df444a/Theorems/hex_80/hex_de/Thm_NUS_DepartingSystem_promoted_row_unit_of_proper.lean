-- Prove2me | Theorems.hex_80.hex_de.Thm_NUS_DepartingSystem_promoted_row_unit_of_proper
-- name    : NUS.DepartingSystem.promoted_row_unit_of_proper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:26:04.406261+00:00
-- url     : https://prove2.me/theorems/80de2fb6-1cec-53f9-b305-32c9a7ff79eb
-- title:
--   Departing System: promoted row unit of proper
-- statement:
--   A proper departing row from a configuration hit by the sample is an actual unit
--   row after promotion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1837-L1852
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1837-L1852

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}

theorem NUS.DepartingSystem.promoted_row_unit_of_proper (st : CompressionState S P C V)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hproper : IsProperDeparture e.1.1 e.1.2 (D.liveType e))
    (T : Finset V) (hiT : e.1.1 ∉ T) (hjT : e.1.2 ∈ T)
    (hhit : ∃ u ∈ T, u ∈ D.liveType e) :
    IsUnitRelation (fun v : {v : V // v ∉ T} =>
      (st.promote T).basis.repr (Submodule.Quotient.mk (D.row e)) (Sum.inr v)) := by sorry
