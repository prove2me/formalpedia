-- Prove2me | Theorems.hex_61.hex_3d.Thm_TCS500_Atlas_TCS7328
-- name    : TCS500.Atlas.TCS7328
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:26.856739+00:00
-- url     : https://prove2.me/theorems/613d03f0-8a01-5853-b347-83d6837f8a95
-- title:
--   Log-log amortized decrease-key in standard pairing heaps (TCS-7328)
-- statement:
--   Does there exist a universal constant $C>0$ such that the standard two-pass pairing heap defined below satisfies
--
--   $$
--   W(\mathcal S)\le C\left(a(\mathcal S)+b(\mathcal S)\log_2(N+2)+c(\mathcal S)\log_2\log_2(N+4)\right)
--   $$
--
--    for every finite legal operation sequence $\mathcal S$ starting from empty heaps and having at most $N\ge1$ live items in total? Here $a$ counts make-heap, insert, meld and find-min operations, $b$ counts delete-min, and $c$ counts decrease-key. The fixed algorithm and work measure $W$ are defined below.
--
--   Each heap is empty or is a single rooted tree of items. Every item has an opaque key in a totally ordered set and a stable identity. Ties are resolved by a fixed total order on identities, so every comparison has a deterministic winner. A parent’s key, including this tie-breaking order, is no greater than a child’s. Children form a left-to-right list. A link of two disjoint trees compares their roots and makes the losing root the new leftmost child of the winner. A cut removes one parent-child edge and detaches the entire child subtree while preserving the order of remaining children.
--
--   Make-heap creates an empty heap. Find-min returns its root, or an empty marker. Insert creates a new singleton item, links it with the heap’s root if present and returns a stable item handle. Meld takes two distinct item-disjoint heaps, links their roots when both are nonempty and returns the resulting heap, invalidating the old heap handles. If either is empty, the other tree is returned. Item handles remain valid until their items are deleted, including through melds.
--
--   Decrease-key receives a heap handle, a handle to an item in it and a new key no larger than its old key. Replace the key. If the item is not the root, cut its entire subtree and link that subtree to the heap root, even if no heap-order violation would have occurred without the cut. If it is the root, no link or cut is needed. The operation’s inputs and membership promises are supplied, so searching for the item is not required.
--
--   Delete-min requires a nonempty heap. Remove its root and detach its children into their existing ordered root list. In the pairing pass, link the first and second roots, then the third and fourth, and so on from left to right, leaving a final unpaired root unchanged. The resulting trees retain their pair order. In the assembly pass, start with the rightmost resulting tree and repeatedly link it to the next tree to its left, moving right to left until one tree remains. This becomes the heap. If the deleted root had no children, the result is empty. Changing the order of either pass, omitting the assembly pass, adding rank-driven restructuring or using multiple retained trees defines a different heap.
--
--   A direct pointer implementation stores a constant number of fields per item, including the key and enough child, sibling and parent information for a cut given a handle in constant time. Comparisons of keys or identities, pointer reads and writes, branches and allocating or releasing a constant-size record are unit-cost primitives. There is no arithmetic on keys and no hidden balancing operation. Let $\lambda$ be the number of links and $\chi$ the number of edges cut, including child edges detached during delete-min. Define
--
--
--   $$
--
--   W(\mathcal S)=a(\mathcal S)+b(\mathcal S)+c(\mathcal S)+\lambda+\chi.
--
--   $$
--
--
--   This is within constant factors of the work of the specified direct implementation. Only this fixed sequential deterministic algorithm is being analyzed.
--
--   The integer $N\ge1$ is a global upper bound on simultaneously live items throughout the sequence, not its total insertions, length, number of heap objects or final size. Sequences may create arbitrarily many heaps, interleave operations on them, merge them and leave items undeleted at the end. Every operation contributes to its count, even if it returns an empty result or changes no key value. The inequality must hold for every $N$ and every sequence obeying that live-item bound, with no uncharged initial nonempty heaps or additive credit depending on the sequence.
--
--   Give a complete, mathematically correct Lean-checked proof or refutation of the displayed total-work bound for the specified standard two-pass pairing heap. A positive answer must use one universal constant with all three simultaneous operation charges. A negative answer must prove that for every proposed constant there are a live-item bound and a legal sequence violating the inequality; a finite example with a larger constant-factor cost is insufficient. The algorithm is fixed, so proving a bound for a modified heap does not answer the question.
-- source:
--   TCS-7328, Log-log amortized decrease-key in standard pairing heaps, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7328. Robert E. Tarjan; Xiaoyang Xu Pure Pairing Heaps, 25 July 2026; Introduction pp.1–2, standard algorithm in §2 pp.3–4, announcement and remaining gap in §10 p.21 https://arxiv.org/abs/2607.23118v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/StructuresExtra.lean (TCS500.Full.D.Extra.pairingHeap).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS7328 :
    TCS500.Full.D.Extra.pairingHeap := by sorry
