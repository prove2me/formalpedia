-- Prove2me | Theorems.hex_68.hex_d6.Thm_AutobidInapprox_edge_ros_arith
-- name    : AutobidInapprox.edge_ros_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:28:34.518731+00:00
-- url     : https://prove2.me/theorems/68d6604c-8772-53dd-9396-721abe68a61c
-- title:
--   RoS computations in the proof of Lemma 3.13
-- statement:
--   These are the two RoS computations in the proof of [Lemma 3.13](p2m:theorem/ca9b7af4-eaef-543d-ab76-f9794464e9dc) (Section A.2, p. 29), which analyzes the competition between the edge autobidder and the incumbent edge autobidder for the incumbent edge item.
--
--   Let $\epsilon>0$, $M>0$, and let $x\in[0,1]$ be the fraction of the incumbent edge item won by the edge autobidder.
--
--   1. **Some $m_{e,\sigma}=M$.** Winning a positive fraction of the item costs at least $1$ per unit, so the edge autobidder's RoS constraint gives $1+\epsilon+x\frac{1+\epsilon}{M}\ge1+x$. If $M\ge2(1+\epsilon)$, then
--   $$1+\epsilon+x\,\frac{1+\epsilon}{M}\ \ge\ 1+x\quad\Longrightarrow\quad x\le2\epsilon.$$
--
--   2. **All $m_{e,\sigma}\le1+\epsilon$, tie at bid $1$.** A binding RoS constraint would read $1+\epsilon+x\frac{1+\epsilon}{M}=\frac{1+\epsilon}{M}+x$. This is impossible when $M\ge1+\epsilon$:
--   $$1+\epsilon+x\,\frac{1+\epsilon}{M}\ \ne\ \frac{1+\epsilon}{M}+x.$$
--
--   Part 1 shows the incumbent edge autobidder wins at least a $1-2\epsilon$ fraction of the item. Part 2 shows that in the contrary case the edge autobidder must strictly outbid the incumbent.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section A.2 (p. 29), proof of Lemma 3.13: '1+eps+x(1+eps)/M >= 1+x => x <= 2 eps' and '1+eps+x(1+eps)/M = (1+eps)/M + x, which is impossible'

import Mathlib
noncomputable section

namespace AutobidInapprox
/-- **The two RoS computations in the proof of Lemma 3.13** (arXiv:2602.09110v1, Section A.2, p. 29).
1. If the edge autobidder wins an `x` fraction of the incumbent edge item at price `≥ 1` while it
   also wins its other items, RoS reads `1 + ε + x(1+ε)/M ≥ 1 + x`; when `M ≥ 2(1+ε)` this forces
   `x ≤ 2ε`.
2. In the tie case the binding RoS constraint would read `1 + ε + x(1+ε)/M = (1+ε)/M + x`, which is
   impossible for `x ∈ [0, 1]`, `ε > 0` and `M ≥ 1 + ε`. -/
theorem edge_ros_arith (ε M x : ℝ) (hε : 0 < ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 * (1 + ε) ≤ M → 1 + x ≤ 1 + ε + x * (1 + ε) / M → x ≤ 2 * ε) ∧
    (1 + ε ≤ M → 1 + ε + x * (1 + ε) / M ≠ (1 + ε) / M + x) := by
  sorry
end AutobidInapprox
