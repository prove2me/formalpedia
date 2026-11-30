-- Prove2me | Theorems.hex_9d.hex_85.Thm_ChenCapacityTerminals_Exact_AppA_full_groups_blocks
-- name    : ChenCapacityTerminals.Exact.AppA.full_groups_blocks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:58:15.452223+00:00
-- url     : https://prove2.me/theorems/9d8527d2-d97c-5ecd-b7c6-448edb447dbb
-- title:
--   Prop. A.1: a sorted tail list of consecutive $d$-blocks has exactly those blocks as its full groups
-- statement:
--   This formalizes how the full groups of Lemma 2.2 of the source arise in the construction of Proposition A.1. In Section 2, the external tails of a part are sorted by contributed weight and cut into consecutive full groups of $d$ tails, with fewer than $d$ leftover tails discarded. Proposition A.1 uses this as follows: "For each $C_i$ and offset $h$, its $b$ matching tails each contribute $bz_h$, immediately followed in the sorted list by anchor $a_h$ with mass $bz_h-1$. This is one full group of exactly $d$ tails."
--
--   Let $d$ be a positive integer, and let $\ell_1,\dots,\ell_K$ be lists of vertices, each of length exactly $d$. Let $t$ be a list of fewer than $d$ vertices. If the sorted tail list is the concatenation
--   $$
--   x=\ell_1\,\ell_2\cdots\ell_K\,t ,
--   $$
--   then its full groups are exactly the vertex sets of the blocks:
--   $$
--   \mathrm{fullGroups}_d(x)=\bigl(\mathrm{set}(\ell_1),\dots,\mathrm{set}(\ell_K)\bigr).
--   $$
--
--   In Proposition A.1, $d=b+1$, and the block of offset $h$ consists of the $b$ matching tails, which have equal contribution $bz_h$, followed by the anchor $a_h$ of contribution $bz_h-1$. The offsets are sorted by decreasing $z_h$. So every full group of a target cluster contains exactly one anchor, as used by `ChenCapacityTerminals.Exact.AppA.greedy_avoids_targets`.
--
--   **Formalization Note.** `fullGroups d xs` is the mission's definition: group $i<\lfloor|xs|/d\rfloor$ is the set of entries $id,\dots,id+d-1$ of `xs`. The blocks are given as a list of lists `L`, so the tail list is `L.flatten ++ t`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2 full groups of d sorted tails (Lemma 2.2, p. 4) and Appendix A, proof of Proposition A.1 (p. 14: 'its b matching tails each contribute b z_h, immediately followed in the sorted list by anchor a_h with mass b z_h - 1. This is one full group of exactly d tails').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.AppA

theorem full_groups_blocks (d : ℕ) (L : List (List ℕ)) (t : List ℕ) (hL : ∀ l ∈ L, l.length = d)
    (ht : t.length < d) :
    -- a sorted tail list made of consecutive blocks of exactly d tails, followed by fewer than d
    -- leftover tails, has the blocks themselves as its full groups
    fullGroups d (L.flatten ++ t) = L.map List.toFinset := by sorry

end ChenCapacityTerminals.Exact.AppA
