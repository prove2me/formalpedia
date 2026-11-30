-- Prove2me | Theorems.hex_8b.hex_80.Thm_SignFreeOracle_Separation_Indist_attached_copies
-- name    : SignFreeOracle.Separation.Indist.attached_copies
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:29:08.561475+00:00
-- url     : https://prove2.me/theorems/8b808452-324f-4dda-bd9b-1787cc0486de
-- title:
--   Attached copies of {\sqrt n}$ around the closure
-- statement:
--   **Attached copies of the self-similar tree around the closure.**
--
--   Let $n$ be admissible and sufficiently large. Let $B$ be a base graph on $N_B$ vertices satisfying the base conditions: connected, $n$-regular, of girth at least $100n^2\sqrt n\log n$, and with $2^{n^3\log^2 n}\le N_B\le 2^{2n^3\log^2 n}$. Let $G_{\mathrm{YES}}$ be the YES graph on $2^{\mathrm{bits}(n)}$ vertices. Let $U$ be any vertex set, let $S$ be the seed closure of $U$ in $B$ (with path length parameter $r=2\ell+3$, $\ell=\mathrm{depth}(n,\sqrt n)$), and let $\partial U$ be the boundary: the base vertices at base distance exactly $\ell+1$ from $S$. Write $T=T_{\sqrt n}$ for the self-similar tree $\mathrm{selfSimilar}(n,\sqrt n)$, with root $0$ and marked leaves $\mathrm{marked}(T)$.
--
--   Then $T$ is nonempty, its root is not marked, and there are
--
--   1. a set $W$ of vertices (the retained vertices outside the boundary);
--   2. a finite set $C$ of *copies* with $|C|\le n\,|S|$ (one copy for each base edge $uv$ with $u\in S$, $v\notin S$);
--   3. for every copy $c$, an embedding $\iota_c$ of the vertices of $T$ into the vertices of $G_{\mathrm{YES}}$, and an attaching vertex $p_c$;
--
--   such that the following hold.
--
--   - Every vertex of $U$ lies in $W$ or is isolated in $G_{\mathrm{YES}}$.
--   - $W\cap\partial U=\emptyset$, and every $G_{\mathrm{YES}}$-neighbour of a vertex of $W$ lies in $W\cup\partial U$.
--   - Every boundary vertex is $\iota_c(i)$ for some copy $c\in C$ and some marked leaf $i$ of $T$.
--   - For every $c\in C$:
--     1. $\iota_c$ is injective, its image avoids $U$, and every vertex in its image has a neighbour.
--     2. For every vertex $i\ne 0$ of $T$ that is not marked, the $G_{\mathrm{YES}}$-neighbourhood of $\iota_c(i)$ is exactly $\iota_c$ of the $T$-neighbourhood of $i$.
--     3. The $G_{\mathrm{YES}}$-neighbourhood of $\iota_c(0)$ is $\iota_c$ of the $T$-neighbourhood of $0$, together with $p_c$, and $p_c$ is not in the image of $\iota_c$.
--     4. A vertex of $W$ outside the image of $\iota_c$ can be adjacent to the image of $\iota_c$ only at $\iota_c(0)$.
--
--   This is the structural content behind Proposition 4.1 and the proof of Theorem 4.4 in the source. Around the closure, the YES graph consists of the closure, its decorations, and at most $n|S|$ pendant copies of $T_{\sqrt n}$. Each copy is attached at its root to a closure vertex, and its marked leaves form the boundary. The statement is used to reduce exploring the boundary to the tree-exploration bound for a single copy of $T_{\sqrt n}$.
--
--   **Formalization Note** The copies are indexed by pairs of base vertices; $\iota_c$ and $p_c$ are arbitrary functions outside $C$.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Proposition 4.1 and its proof (pp. 12-13), and proof of Theorem 4.4 (pp. 14-15): structure of the YES graph around the closure, attached copies of T_sqrt(n)

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family

set_option autoImplicit false

namespace SignFreeOracle.Separation.Indist

open SignFreeOracle.Separation

theorem attached_copies : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    ∀ (NB : ℕ) (B : SimpleGraph (Fin NB)), BaseConditions n NB B →
    ∀ (U : Set (Fin (2 ^ bits n))),
    0 < (selfSimilar n (Nat.sqrt n)).size ∧ 0 ∉ (selfSimilar n (Nat.sqrt n)).marked ∧
    ∃ (W : Set (Fin (2 ^ bits n))) (C : Finset (Fin NB × Fin NB))
      (ι : Fin NB × Fin NB → Fin (selfSimilar n (Nat.sqrt n)).size → Fin (2 ^ bits n))
      (par : Fin NB × Fin NB → Fin (2 ^ bits n)),
      C.card ≤ n * (seedClosure n NB B U).ncard ∧
      (∀ x ∈ U, x ∈ W ∨ ∀ y, ¬ (yesGraph n NB B).Adj x y) ∧
      (∀ x ∈ W, x ∉ boundary n NB B U) ∧
      (∀ x ∈ W, ∀ y, (yesGraph n NB B).Adj x y → y ∈ W ∨ y ∈ boundary n NB B U) ∧
      (∀ x ∈ boundary n NB B U, ∃ c ∈ C, ∃ i : Fin (selfSimilar n (Nat.sqrt n)).size,
        i.val ∈ (selfSimilar n (Nat.sqrt n)).marked ∧ x = ι c i) ∧
      ∀ c ∈ C, Function.Injective (ι c) ∧
        (∀ i, ι c i ∉ U) ∧
        (∀ i, ∃ y, (yesGraph n NB B).Adj (ι c i) y) ∧
        (∀ i : Fin (selfSimilar n (Nat.sqrt n)).size, i.val ≠ 0 →
          i.val ∉ (selfSimilar n (Nat.sqrt n)).marked → ∀ y,
          ((yesGraph n NB B).Adj (ι c i) y ↔
            ∃ j, (treeGraph (selfSimilar n (Nat.sqrt n))).Adj i j ∧ y = ι c j)) ∧
        (∀ i : Fin (selfSimilar n (Nat.sqrt n)).size, i.val = 0 → ∀ y,
          ((yesGraph n NB B).Adj (ι c i) y ↔
            y = par c ∨ ∃ j, (treeGraph (selfSimilar n (Nat.sqrt n))).Adj i j ∧ y = ι c j)) ∧
        (∀ i, par c ≠ ι c i) ∧
        (∀ x ∈ W, (∀ i, x ≠ ι c i) → ∀ i, (yesGraph n NB B).Adj x (ι c i) → i.val = 0) := by sorry

end SignFreeOracle.Separation.Indist
