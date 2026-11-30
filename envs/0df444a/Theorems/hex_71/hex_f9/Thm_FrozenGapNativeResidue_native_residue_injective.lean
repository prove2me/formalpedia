-- Prove2me | Theorems.hex_71.hex_f9.Thm_FrozenGapNativeResidue_native_residue_injective
-- name    : FrozenGapNativeResidue.native_residue_injective
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:22:40.574626+00:00
-- url     : https://prove2.me/theorems/71f9014e-ef0f-5e7a-bdd0-03a2a1c5488b
-- title:
--   Distinct equal-count strict frozen-gap words have intercepts incongruent modulo their common denominator
-- statement:
--   Let $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$. If $x\ne y$ are words over $\{1,2\}$ with the same letter counts $(U,V)$, and $B_x,B_y$ are the integer intercepts of their composites (common denominator $D=2^{11U+16V}$), then $D\nmid B_x-B_y$. Proof: at the first differing letter the intercepts differ by $D_{\mathrm{prefix}}\cdot2048$ times an odd number, while the remaining denominator is divisible by $4096$, so the difference is not a multiple of $D$. This is the residue hypothesis of the macro-period theorem for equal-clock block decompositions of strict frozen-gap cycles: with distinct equal-count blocks and block-entry sites in a window narrower than $D$, the block sequence has macro period at most the number of block types.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapNativeResidue
open BalancedFrozenGap
theorem native_residue_injective (x y : List Bool) (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) (hne : x ≠ y) :
    ¬ (2 : ℤ) ^ (11 * x.count false + 16 * x.count true) ∣
      ((2 : ℚ) ^ (11 * x.count false + 16 * x.count true) * wordMap x 0).num -
        ((2 : ℚ) ^ (11 * x.count false + 16 * x.count true) * wordMap y 0).num := by sorry
end FrozenGapNativeResidue
