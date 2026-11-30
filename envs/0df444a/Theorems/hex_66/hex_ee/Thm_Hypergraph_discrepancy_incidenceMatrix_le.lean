-- Prove2me | Theorems.hex_66.hex_ee.Thm_Hypergraph_discrepancy_incidenceMatrix_le
-- name    : Hypergraph.discrepancy_incidenceMatrix_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:50:32.620386+00:00
-- url     : https://prove2.me/theorems/66ee8a5e-6c8f-4388-b41c-c83d31afb377
-- title:
--   Hypergraph: discrepancy incidence Matrix le
-- statement:
--   The Beck–Fiala conjecture, with constant `36`: if every vertex of a hypergraph lies in at
--   most `t` edges, then its incidence matrix has discrepancy at most `36 * √t`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L63-L69
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/BeckFiala.lean#L63-L69

module
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
public import Definitions.hex_ae.hex_4c.Def_Komlos_BeckFiala
set_option autoImplicit true
@[expose] public section
public section
open Hypergraph
open Komlos Finset
variable {α : Type*} {H : Hypergraph α}

theorem Hypergraph.discrepancy_incidenceMatrix_le {t : ℕ} (hV : V(H).Finite)
    (hdeg : ∀ x ∈ V(H), {e ∈ E(H) | x ∈ e}.ncard ≤ t) :
    discrepancy (H.incidenceMatrix hV) ≤ 36 * Real.sqrt t := by sorry
