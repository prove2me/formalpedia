-- Prove2me | Theorems.hex_a0.hex_09.Thm_AHU_UnionFind_lemma_4_5
-- name    : AHU.UnionFind.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:56:38.341504+00:00
-- url     : https://prove2.me/theorems/a0092885-a839-5cd9-aa58-9885a1adf008
-- title:
--   Lemma 4.5 — $D(c,l,h)$ is finite for all $c,l,h>0$
-- statement:
--   For all integers $c,l,h>0$ there is a smallest $k$ (namely $D(c,l,h)$) such that $k\ge h$ and, whenever every subtree of $T(k)$ whose root has height $h$ is replaced by an arbitrary tree with $l$ leaves and height at least $1$, a PF of length $c$ can be performed on each leaf of the resulting tree in turn (in a suitable order).
--
--   Differences from the source:
--   - reading: D(c, l, h) is the smallest k such that if we replace every subtree in T(k) whose root has height h … → the smallest k ≥ h with that property; reason: the replacement presupposes vertices of height h; the book's basis D(1, l, h) = h (p. 138) holds only under this reading
--   - reading: we may perform a PF of length c on each leaf in the resulting tree → the leaves of the resulting tree, each exactly once, in some order in which successive PFs of length c are all possible; reason: PFs change the tree, so they are performed in sequence; the proof chooses the order
--   - encoding: D(c, l, h) is defined (i.e., finite) → ∃ k, IsD c l h k (k satisfies the property and no smaller k does); reason: the least element exists iff the property holds for some k
--   - encoding: any tree having l leaves and height at least 1 → any RootedTree on a finite type with exactly l leaves whose root has a son; reason: the root has a son iff the height is ≥ 1
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 4.5, p. 138

import Mathlib
import Definitions.hex_33.hex_d4.Def_AHU_UnionFind_DFunction

namespace AHU.UnionFind

/-- **Lemma 4.5 (AHU 1974, p. 138).** `D(c, l, h)` is defined (i.e., finite) for all `c`, `l`, and
`h` greater than zero: there is a smallest `k` such that, however every subtree of `T(k)` whose
root has height `h` is replaced by a tree with `l` leaves and height at least 1, a PF of length `c`
can be performed on each leaf of the resulting tree. -/
theorem lemma_4_5 (c l h : ℕ) (hc : 0 < c) (hl : 0 < l) (hh : 0 < h) :
    ∃ k : ℕ, IsD c l h k := by sorry

end AHU.UnionFind
