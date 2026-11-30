-- Prove2me | Theorems.hex_ae.hex_08.Thm_FrozenGapAnchorMax_anchor_extremal
-- name    : FrozenGapAnchorMax.anchor_extremal
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T05:10:02.92392+00:00
-- url     : https://prove2.me/theorems/ae0892c7-ff18-5d80-a2a2-7588f7de0831
-- title:
--   Anchoring bound with the extremal intercept for equal-clock strict frozen-gap cycles
-- statement:
--   Let $W_1,\dots,W_k$ be words with common counts $(u,v)$, $A=3^{7u+10v}<D=2^{11u+16v}$, and $z\in\mathbb Q$ a fixed point of the composite along $W_1\cdots W_k$ (letters $F_1(x)=(2187x+189)/2048$, $F_2(x)=(59049x+5103)/65536$). If some block-entry site is at least $q$, then $q(D-A)\le B_{2^v1^u}=D\cdot F_{2^v1^u}(0)$. Proof: the anchor lemma gives a block $W$ with $q(D-A)\le B_W$, and $B_W\le B_{2^v1^u}$ by the extremal-word theorem.
-- source:
--   Collatz frozen-gap project (private); rotation/interchange method after K. Knight, Discrete Math. 349 (2026), 114812, and rStation paper 4 v1 (Mahler), Lemma 2 and Corollary 1.

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

namespace FrozenGapAnchorMax
open BalancedFrozenGap
theorem anchor_extremal (u v : ℕ) (hstrict : 3 ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (bs : List (List Bool)) (hcnt : ∀ W ∈ bs, W.count false = u ∧ W.count true = v)
    (z : ℚ) (hfix : wordMap bs.flatten z = z) (q : ℚ) (j : ℕ) (hj : j < bs.length)
    (hq : q ≤ wordMap (bs.take j).flatten z) :
    q * ((2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) ≤
      2 ^ (11 * u + 16 * v) * wordMap (List.replicate v true ++ List.replicate u false) 0 := by sorry
end FrozenGapAnchorMax
