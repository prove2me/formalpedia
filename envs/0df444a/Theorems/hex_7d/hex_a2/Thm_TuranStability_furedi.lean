-- Prove2me | Theorems.hex_7d.hex_a2.Thm_TuranStability_furedi
-- name    : TuranStability.furedi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:23.52505+00:00
-- url     : https://prove2.me/theorems/7da2b6be-9668-5cc0-bda5-1ea03ac4f0ba
-- title:
--   Turan Stability: furedi
-- statement:
--   **Füredi's theorem (2015).** If `G` is a `K_{p+1}`-free graph on `n` vertices with at least
--   `turanNumber n p - t` edges, then `G` has a `p`-colourable (i.e. `p`-partite) subgraph `H` with
--   at least `e(G) - t` edges.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L45-L48
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L45-L48

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_a5.hex_86.Thm_TuranStability_Furedi_furedi

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {V : Type*} [Fintype V]

theorem TuranStability.furedi (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p) (hG : G.CliqueFree (p + 1))
    (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.Colorable p ∧ G.edgeSet.ncard ≤ H.edgeSet.ncard + t := by sorry
