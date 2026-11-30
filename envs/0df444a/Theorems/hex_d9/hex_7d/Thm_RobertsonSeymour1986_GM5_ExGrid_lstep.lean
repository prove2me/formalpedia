-- Prove2me | Theorems.hex_d9.hex_7d.Thm_RobertsonSeymour1986_GM5_ExGrid_lstep
-- name    : RobertsonSeymour1986.GM5.ExGrid.lstep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:00.664851+00:00
-- url     : https://prove2.me/theorems/d97d4aef-a21e-5459-8cd4-02b6a8cf966d
-- title:
--   One routing step: a path that spares a fraction of every other linkage
-- statement:
--   Let $r\ge2$ and suppose $G$ has no $r\times r$ grid minor. Let $\mathcal P$ be a nonempty linkage of $S$–$T$ paths through $C$, and for $l<L$ let $\mathcal Q_l$ be a linkage of at least $b$ paths from $S'_l$ to $T'_l$ through $C$, where $b\ge2(N_r+1)$ and $|\mathcal P|\ge 2L D_r^2 b$. Then some $P\in\mathcal P$ has the property that for every $l$ there is a linkage of at least $b/c_r$ paths from $S'_l$ to $T'_l$ through $C$, all disjoint from $P$.
--
--   This is the inductive step in the proof of Theorem 9 of Diestel–Jensen–Gorbunov–Thomassen (choice of $P_{pq}$ and shrinking of the later sets $\mathcal P_{ij}$).
--
--   **Formalization Note** Paths are duplicate-free vertex lists (`IsPathL`); an $S$–$T$ path through $C$ (`IsCPath`) has its first vertex in $S$, its last in $T$ and all other vertices in $C$; a linkage (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, Theorem 9, conditions (i)-(v) and Lemma 6.

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_54.hex_22.Def_RobertsonSeymour1986_GM5_grid
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem lstep (r : ℕ) (hr : 2 ≤ r) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ¬ IsMinor (grid r) G) (C S T : Finset V) (P : List (List V)) (hP : IsLinkage G C S T P)
    (hPne : P ≠ []) (L : ℕ) (S' T' : Fin L → Finset V) (Q : Fin L → List (List V))
    (hQ : ∀ l, IsLinkage G C (S' l) (T' l) (Q l)) (b : ℕ) (hb : ∀ l, b ≤ (Q l).length)
    (hbt : 2 * (Nrows r + 1) ≤ b) (ha : 2 * L * Dcols r ^ 2 * b ≤ P.length) :
    ∃ p ∈ P, ∀ l, ∃ L' : List (List V), IsLinkage G C (S' l) (T' l) L' ∧
      b ≤ cfac r * L'.length ∧ ∀ q ∈ L', ∀ v ∈ q, v ∉ p := by sorry

end RobertsonSeymour1986.GM5.ExGrid
