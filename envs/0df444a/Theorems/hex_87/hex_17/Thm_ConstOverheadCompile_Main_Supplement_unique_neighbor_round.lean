-- Prove2me | Theorems.hex_87.hex_17.Thm_ConstOverheadCompile_Main_Supplement_unique_neighbor_round
-- name    : ConstOverheadCompile.Main.Supplement.unique_neighbor_round
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T08:30:26.653482+00:00
-- url     : https://prove2.me/theorems/87176ca2-f14e-5db9-93ab-0e8856acd101
-- title:
--   Lossless-expander compaction — unique-neighbor matching round
-- statement:
--   Given a bipartite multigraph represented by thirteen labeled outgoing ports per left vertex, assume a marked left set $S$ has at least $11|S|$ distinct neighbors. At least half of the marked vertices have a port whose endpoint is incident to exactly one port from the marked set. A simultaneous choice of one such port for these vertices gives an injective matching. Each chosen endpoint has no incident edge from any other vertex still marked (and no duplicate marked port). Consequently, after removing these matched vertices their endpoints cannot be chosen again by the remaining vertices. This is the local matching round for the sparse-compaction proof.
-- source:
--   Supporting lemma for size-only parity multiselection; applied with SATotalCoeffLB.L15.lossless_expander_exists.

import Mathlib
open Finset
open scoped BigOperators

namespace ConstOverheadCompile.Main.Supplement

theorem unique_neighbor_round (r : ℕ)
    (nbr : Fin (6*r) → Fin 13 → Fin r) (S : Finset (Fin (6*r)))
    (hexp : 11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) :
    ∃ (G : Finset (Fin (6*r))) (choosePort : Fin (6*r) → Fin 13),
      G ⊆ S ∧ S.card ≤ 2 * G.card ∧
      ∀ i ∈ G, ∀ j ∈ S, ∀ p : Fin 13,
        nbr i (choosePort i) = nbr j p → j = i ∧ p = choosePort i := by sorry
end ConstOverheadCompile.Main.Supplement
