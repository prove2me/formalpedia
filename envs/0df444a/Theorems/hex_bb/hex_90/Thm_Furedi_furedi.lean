-- Prove2me | Theorems.hex_bb.hex_90.Thm_Furedi_furedi
-- name    : Furedi.furedi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:12.62851+00:00
-- url     : https://prove2.me/theorems/bb904c39-961d-5a3a-8983-70fbaf375c65
-- title:
--   Furedi: furedi
-- statement:
--   **Füredi's theorem (2015).** If `G` is a `K_{p+1}`-free graph on `n` vertices with at least
--   `turanNumber n p - t` edges, then `G` has a `p`-colourable (i.e. `p`-partite) subgraph `H` with
--   at least `e(G) - t` edges.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L215-L228
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L215-L228

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem Furedi.furedi (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p) (hG : G.CliqueFree (p + 1))
    (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable p ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard + t := by sorry
