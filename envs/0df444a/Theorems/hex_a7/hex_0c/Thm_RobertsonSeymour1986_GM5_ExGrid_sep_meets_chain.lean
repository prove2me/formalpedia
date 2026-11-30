-- Prove2me | Theorems.hex_a7.hex_0c.Thm_RobertsonSeymour1986_GM5_ExGrid_sep_meets_chain
-- name    : RobertsonSeymour1986.GM5.ExGrid.sep_meets_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:27:41.885615+00:00
-- url     : https://prove2.me/theorems/a70cde57-6bc6-5c7c-b64c-701cd7b4c9af
-- title:
--   A separator meets every walk
-- statement:
--   Let $G$ be a graph and $U,S,T,W\subseteq V(G)$, and suppose $W$ meets every $S$–$T$ path of $G$ whose vertices lie in $U$. Then $W$ also meets every walk of $G$ (a nonempty vertex sequence with consecutive vertices adjacent, repetitions allowed) that starts in $S$, ends in $T$ and has all its vertices in $U$.
--
--   Every such walk contains an $S$–$T$ path on a subset of its vertices; this lemma lets separation arguments work with concatenated walks.
-- source:
--   Standard.

import Mathlib
import Definitions.hex_47.hex_44.Def_Menger_Linkage

namespace RobertsonSeymour1986.GM5.ExGrid

theorem sep_meets_chain {V : Type} [DecidableEq V] (G : SimpleGraph V) (U S T W : Finset V)
    (hW : Menger.IsABSep G U S T W) (p : List V) (hp : p ≠ []) (hc : List.IsChain G.Adj p)
    (hU : ∀ v ∈ p, v ∈ U) (hs : ∃ a, p.head? = some a ∧ a ∈ S)
    (ht : ∃ b, p.getLast? = some b ∧ b ∈ T) : ∃ w ∈ W, w ∈ p := by sorry

end RobertsonSeymour1986.GM5.ExGrid
