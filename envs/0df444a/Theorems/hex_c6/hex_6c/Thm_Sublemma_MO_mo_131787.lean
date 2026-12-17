-- Prove2me | Theorems.hex_c6.hex_6c.Thm_Sublemma_MO_mo_131787
-- name    : Sublemma.MO.mo_131787
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:34:56.295747+00:00
-- url     : https://prove2.me/theorems/c66c2544-064a-54ff-9ee5-55c7f29e8a63
-- title:
--   The LCA closure of k vertices of a rooted tree has at most 2k - 1 vertices
-- statement:
--   # The LCA closure of k vertices of a rooted tree has at most 2k - 1 vertices
--
--   Source: https://mathoverflow.net/questions/131787
--   Credit: @zarnab222-dev
--
--   The asker starts from k vertices of a rooted tree and repeatedly applies the lowest common
--   ancestor operator, and states: In this way we construct a tree that contains the k original
--   vertices and has at most 2k-1 vertices in total (easy to see). This file states that bound.
--   A finite rooted tree is encoded by its ancestor order: a finite type with a meet-semilattice
--   structure (x <= y means x is an ancestor of y, the meet is the lowest common ancestor) in
--   which the ancestors of every vertex form a chain. One LCA round adds to a vertex set T all
--   meets of pairs from T; the claim is that every number m of rounds, started from a nonempty
--   set S of k vertices, yields at most 2k - 1 vertices.
-- source:
--   https://mathoverflow.net/questions/131787

import Mathlib
import Definitions.hex_da.hex_62.Def_Sublemma_Rem_mo_131787

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_131787 : ∀ (α : Type) [Fintype α] [DecidableEq α] [SemilatticeInf α],
    (∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) →
    ∀ S : Finset α, S.Nonempty → ∀ m : ℕ, (lcaStep^[m] S).card ≤ 2 * S.card - 1 := by sorry
end Sublemma.MO
