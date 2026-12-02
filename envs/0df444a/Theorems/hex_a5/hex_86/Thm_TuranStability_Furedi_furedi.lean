-- Prove2me | Theorems.hex_a5.hex_86.Thm_TuranStability_Furedi_furedi
-- name    : TuranStability.Furedi.furedi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:59.049484+00:00
-- url     : https://prove2.me/theorems/a586d4d9-c3a8-5965-b840-5f1344451f32
-- title:
--   Furedi: furedi
-- statement:
--   **Füredi's theorem (2015).** If `G` is a `K_{p+1}`-free graph on `n` vertices with at least
--   `turanNumber n p - t` edges, then `G` has a `p`-colourable (i.e. `p`-partite) subgraph `H` with
--   at least `e(G) - t` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L215-L228
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L215-L228

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem TuranStability.Furedi.furedi (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p) (hG : G.CliqueFree (p + 1))
    (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable p ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard + t := by sorry

alias «Furedi».«furedi» := TuranStability.Furedi.furedi
