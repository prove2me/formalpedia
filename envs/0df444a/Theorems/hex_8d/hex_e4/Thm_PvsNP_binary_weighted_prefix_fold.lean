-- Prove2me | Theorems.hex_8d.hex_e4.Thm_PvsNP_binary_weighted_prefix_fold
-- name    : PvsNP.binary_weighted_prefix_fold
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T01:56:25.289982+00:00
-- url     : https://prove2.me/theorems/8de40f51-1372-5263-843d-f916d68c0934
-- title:
--   Binary prefix sums of weighted paths by two additive channels
-- statement:
--   Let each layer of a fixed-width binary scan have a zero and a one additive transformation on an additive commutative monoid. For a binary address $j$, sum the evaluated states from all addresses of the same width strictly preceding $j$ in lexicographic order. This sum is obtained by scanning the bits of $j$ once with two state channels. The equal channel follows the selected transformation. The smaller channel propagates through the sum of the zero and one transformations and also receives the equal channel through the zero transformation whenever the corresponding address bit is one.
-- source:
--   An exact lexicographic-prefix transfer for the matrix-product representation of ordered branching programs. Related representation: Forbes and Shpilka, Quasipolynomial-time Identity Testing of Non-Commutative and Read-Once Oblivious Algebraic Branching Programs, FOCS 2013, https://arxiv.org/abs/1209.2408 .

import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.List.Basic

theorem PvsNP.binary_weighted_prefix_fold {V : Type} [AddCommMonoid V] (layers : List (Bool → (V →+ V)))
    (bits : List Bool) (sameWidth : bits.length = layers.length) (initial : V) :
    let catalog := bits.foldr (fun bit (part : List (List Bool) × List (List Bool)) =>
      (part.1.map (false :: ·) ++ part.1.map (true :: ·),
        if bit then part.1.map (false :: ·) ++ part.2.map (true :: ·)
        else part.2.map (false :: ·))) ([[]], [])
    let drive := fun (layers : List (Bool → (V →+ V))) (digits : List Bool) (seed : V) =>
      (layers.zip digits).foldl (fun acc entry => entry.1 entry.2 acc) seed
    let pairDrive := fun (layers : List (Bool → (V →+ V))) (digits : List Bool) (seed : V × V) =>
      (layers.zip digits).foldl (fun acc entry =>
        (entry.1 entry.2 acc.1, entry.1 false acc.2 + entry.1 true acc.2 +
          if entry.2 then entry.1 false acc.1 else 0)) seed
    (pairDrive layers bits (initial, 0)).2 = (catalog.2.map (fun word => drive layers word initial)).sum := by sorry
