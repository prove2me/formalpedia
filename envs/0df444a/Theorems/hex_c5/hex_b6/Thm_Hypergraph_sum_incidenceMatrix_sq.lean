-- Prove2me | Theorems.hex_c5.hex_b6.Thm_Hypergraph_sum_incidenceMatrix_sq
-- name    : Hypergraph.sum_incidenceMatrix_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:49:13.757309+00:00
-- url     : https://prove2.me/theorems/c5b651d3-1ea2-5850-96f5-c61237b1f4b9
-- title:
--   Hypergraph: sum incidence Matrix sq
-- statement:
--   The squared entries of a column of the incidence matrix count the edges containing the
--   vertex.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L49-L59
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L49-L59

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}

theorem Hypergraph.sum_incidenceMatrix_sq (hV : V(H).Finite) (x : hV.toFinset) :
    ∑ e, H.incidenceMatrix hV e x ^ 2 = {e ∈ E(H) | (x : α) ∈ e}.ncard := by sorry
