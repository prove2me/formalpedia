-- Prove2me | Theorems.hex_87.hex_b5.Thm_Sublemma_Combinatorics_restrictDecomposition
-- name    : Sublemma.Combinatorics.restrictDecomposition
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T18:40:50.539343+00:00
-- url     : https://prove2.me/theorems/87b5eac8-9ed3-58bd-b69a-d4eecb7d5543
-- title:
--   Restricting a bounded-degree forest decomposition
-- statement:
--   Pulling back an edge partition of $F$ into $d$-bounded-degree forests along an injective graph homomorphism $e : G \hookrightarrow F$ yields an edge partition of $G$ into $d$-bounded-degree forests with the same index set $\iota$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/GraphDecomposition.lean

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic

namespace Sublemma.Combinatorics
theorem restrictDecomposition {V W ι : Type*} [Finite W] {G : SimpleGraph V} {F : SimpleGraph W}
    (e : V ↪ W) (he : ∀ u v, G.Adj u v → F.Adj (e u) (e v))
    (D : ι → SimpleGraph W) {d : ℕ}
    (hD : ∀ i, (D i).IsAcyclic ∧ ∀ w, ((D i).neighborSet w).ncard ≤ d)
    (part : ∀ u v, F.Adj u v ↔ ∃! i, (D i).Adj u v) :
    ∃ E : ι → SimpleGraph V,
      (∀ i, (E i).IsAcyclic ∧ (∀ v, ((E i).neighborSet v).ncard ≤ d) ∧ E i ≤ G) ∧
      ∀ u v, G.Adj u v ↔ ∃! i, (E i).Adj u v := by sorry
end Sublemma.Combinatorics
