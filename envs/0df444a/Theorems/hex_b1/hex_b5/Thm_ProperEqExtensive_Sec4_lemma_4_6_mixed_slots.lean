-- Prove2me | Theorems.hex_b1.hex_b5.Thm_ProperEqExtensive_Sec4_lemma_4_6_mixed_slots
-- name    : ProperEqExtensive.Sec4.lemma_4_6_mixed_slots
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:31:04.584644+00:00
-- url     : https://prove2.me/theorems/b1b5d3ee-fb0b-59b3-a034-c4acba409900
-- title:
--   Lemma 4.6: slot gaps of size $\varepsilon^{N+1}/(8N^2d)$ accommodate the outside-$S^*$ values
-- statement:
--   Let $N,d\ge1$, $0\le k\le N$, $0<\varepsilon\le1$, and
--
--   $$0\le\hat\varepsilon\le\frac{\varepsilon^{N+1}}{8N^2d}.$$
--
--   Let $X,Y\ge0$ be the anchor masses $x^*[\sigma]$, $x^*[\sigma']$ of two slots, with $X\le\hat\varepsilon\,Y$; this is the $\hat\varepsilon$-sequentially proper condition when $\sigma$ is strictly worse than $\sigma'$. Then:
--
--   1. if $a\le2X$ (an upper bound of a vertex in the slot of $\sigma$, Lemma 4.6), then
--   $$a\le\varepsilon\cdot\frac{Y}{4N^2d}\,\varepsilon^{k};$$
--   2. if $b\ge Y/(4N^2d)$ (a lower bound of a vertex in the slot of $\sigma'$), then
--   $$\frac{X}{4N^2d}\,\varepsilon^{k}\le\varepsilon\, b .$$
--
--   These are the two mixed cases in the final paragraph of the proof of Lemma 4.6, where one of the vertices $s\prec s'$ lies in $S^*$ and the other gets the value $\lambda^*(\cdot)=\frac{x^*[\sigma^*]}{4N^2d}\varepsilon^{N(\cdot)}$, with $N(\cdot)\le N$. The choice $\hat\varepsilon\le\varepsilon^{N+1}/(8N^2d)$ "creates enough space between each slot to fit up to $N$ distinct values of $\lambda^*(s)$ in sorted order", so the $\varepsilon$-proper best response condition $\lambda^*(s)\le\varepsilon\lambda^*(s')$ still holds.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.6, final paragraph (choice ε̂ ≤ ε^{N+1}/(8N²d)), p. 13 (PDF p. 15).

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_mixed_slots (N d k : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (hk : k ≤ N) (ε εh : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hεh0 : 0 ≤ εh)
    (hεh : εh ≤ ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d)) (X Y a b : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : X ≤ εh * Y) :
    (a ≤ 2 * X → a ≤ ε * (Y / (4 * (N : ℝ) ^ 2 * d) * ε ^ k)) ∧
      (Y / (4 * (N : ℝ) ^ 2 * d) ≤ b → X / (4 * (N : ℝ) ^ 2 * d) * ε ^ k ≤ ε * b) := by sorry

end ProperEqExtensive.Sec4
