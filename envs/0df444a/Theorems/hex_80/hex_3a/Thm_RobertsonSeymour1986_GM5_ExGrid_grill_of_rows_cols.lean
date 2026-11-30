-- Prove2me | Theorems.hex_80.hex_3a.Thm_RobertsonSeymour1986_GM5_ExGrid_grill_of_rows_cols
-- name    : RobertsonSeymour1986.GM5.ExGrid.grill_of_rows_cols
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:21.905129+00:00
-- url     : https://prove2.me/theorems/803a8059-2353-52ef-8f97-77eb84669d71
-- title:
--   Rows and columns with orderly intersections give a grill minor
-- statement:
--   Let $G$ be a graph, $N\ge1$, $D\ge0$. Suppose $R_0,\dots,R_{N-1}$ are disjoint paths, each $R_s$ the concatenation of $D$ nonempty consecutive segments $R_s^0,\dots,R_s^{D-1}$, and $V_0,\dots,V_{D-1}$ are disjoint paths such that $V_n$ meets every $R_s$, and meets $R_s$ only inside the segment $R_s^n$. Then $G$ has a minor which is an $(N,D)$-grill.
--
--   The branch set of $(s,n)$ is the segment $R_s^n$ together with the pieces of $V_n$ that leave $R_s^n$ before reaching another row; this is the contraction step in the proof of Lemma 8 of Diestel–Jensen–Gorbunov–Thomassen.
--
--   **Formalization Note** Paths are duplicate-free vertex lists (`IsPathL`); an $S$–$T$ path through $C$ (`IsCPath`) has its first vertex in $S$, its last in $T$ and all other vertices in $C$; a linkage (`IsLinkage`) is a list of pairwise vertex-disjoint such paths.
-- source:
--   Diestel, Jensen, Gorbunov, Thomassen, Highly connected sets and the excluded grid theorem, J. Combin. Theory Ser. B 75 (1999) 61-73, proof of Lemma 8.

import Mathlib
import Definitions.hex_75.hex_f5.Def_RobertsonSeymour1986_GM5_IsMinor
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

namespace RobertsonSeymour1986.GM5.ExGrid

theorem grill_of_rows_cols {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N D : ℕ)
    (hN : 0 < N) (seg : Fin N → Fin D → List V) (col : Fin D → List V)
    (hrow : ∀ s, IsPathL G (List.ofFn (seg s)).flatten)
    (hseg : ∀ s n, seg s n ≠ [])
    (hrowdisj : ∀ s s', s ≠ s' → ∀ v ∈ (List.ofFn (seg s)).flatten,
      v ∉ (List.ofFn (seg s')).flatten)
    (hcol : ∀ n, IsPathL G (col n))
    (hcoldisj : ∀ n n', n ≠ n' → ∀ v ∈ col n, v ∉ col n')
    (hmeet : ∀ n s, ∃ v ∈ col n, v ∈ seg s n)
    (honly : ∀ n s v, v ∈ col n → v ∈ (List.ofFn (seg s)).flatten → v ∈ seg s n) :
    ∃ Γ : SimpleGraph (Fin N × Fin D), IsGrill Γ ∧ IsMinor Γ G := by sorry

end RobertsonSeymour1986.GM5.ExGrid
