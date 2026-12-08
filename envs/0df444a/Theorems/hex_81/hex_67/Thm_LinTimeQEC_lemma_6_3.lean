-- Prove2me | Theorems.hex_81.hex_67.Thm_LinTimeQEC_lemma_6_3
-- name    : LinTimeQEC.lemma_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:47.25048+00:00
-- url     : https://prove2.me/theorems/816724be-5ba9-5eae-b4c9-31d45793bae5
-- title:
--   Lemma 6.3 (p. 36): Z-gadget graphs with near-lossless two-way expansion and spread, asymptotic form (corrected: notation ⊆, d2, Y^{a,b}_i, W ⊆ [r(a,b)])
-- statement:
--   Consider sequences of integers $D_1,D_2,d_1,d_1',d_2,k$ and $s\ge1$ with $D=D_1+D_2\to\infty$, $D_1d_1=D_2d_1'$, $k\le D^{0.1}\le d_1,d_1',d_2$ and $\max(d_1,d_1',d_2)/D\to0$, together with, for all distinct $a,b\in[k]$, integers $r(a,b)$ and partitions $(Y^{a,b}_i)_{i\in[r(a,b)]}$ of $Y_2=[D_2]$ and $(Z^{a,b}_i)_{i\in[r(a,b)]}$ of $Z_2=[D_2]$ with parts of size in $[D_2/(2s),2D_2/s]$. Then for all large indices there are Z-gadgets $H$ with parameters $(D_1,D_2,d_1,d_1',d_2)$ such that
--   - for every $\mu=o_D(1)$ there is $\varepsilon=o_D(1)$ with $|N_{Z_2}(A_1\cup A_2)|\ge(1-\varepsilon)(d_1|A_1|+d_2|A_2|)$ for all $A_1\subseteq Y_1$, $A_2\subseteq Y_2$ with $d_1|A_1|+d_2|A_2|\le\mu D_2$;
--   - the same from $Z_1\cup Z_2$ into $Y_2$;
--   - for all $A_1\subseteq Y_1$, $A_2\subseteq Y_2$, distinct $a,b\in[k]$ and $W\subseteq[r(a,b)]$ with $|W|\ge s\log D/\min\{d_1,d_2\}$: $\sum_{i\in W}|N_{Z_2}(A_1\cup A_2)\cap Z^{a,b}_i|\le64|W|\max\{(d_1|A_1|+d_2|A_2|)/s,\log D\}$;
--   - the same for $B_1\subseteq Z_1$, $B_2\subseteq Z_2$ with $N_{Y_2}(B_1\cup B_2)\cap Y^{a,b}_i$.
--
--   Differences from the source:
--   - reading: o(D), o_D(1), "for any μ = o_D(1) there is ε = o_D(1)" for fixed integers → sequences indexed by j with D_j → ∞, max(d1, d1′, d2)/D → 0 (Tendsto); one graph per large j chosen before μ; ε : ℕ → ℝ with ε_j → 0 depending on μ; reason: asymptotic notation only has meaning along a sequence; the proof samples one graph satisfying all properties w.h.p., then derives ε from μ
--   - correction: A1 ∈ [Y1], A2 ∈ [Y2] (B1 ∈ [Z1], B2 ∈ [Z2]) in the expansion bullets → A1 ⊆ Y1, A2 ⊆ Y2 (B1 ⊆ Z1, B2 ⊆ Z2); reason: notation: the spread bullets write ⊆ for the same objects
--   - correction: d|A2| (and d|B2|) in the first expansion and both spread bounds → d2|A2| (d2|B2|); reason: notation: the hypotheses and the second expansion bullet write d2, and the proof’s final display has d2 (p. 39)
--   - correction: N_{Y2}(B1 ∪ B2) ∩ Z^{a,b}_i in the spread w.r.t. (Y^{a,b}_i) → N_{Y2}(B1 ∪ B2) ∩ Y^{a,b}_i; reason: notation: Z^{a,b}_i ⊆ Z2 is disjoint from Y2, so the printed sum is identically 0; the bullet is headed "Spread w.r.t. (Y^{a,b}_i)"
--   - correction: W ⊆ [s] → W ⊆ [r(a,b)], the index set of the partition; reason: notation: the sum is over parts Z^{a,b}_i, i ∈ [r(a,b)]; indices beyond r(a,b) name no part
--   - encoding: partitions (Y^{a,b}_i), (Z^{a,b}_i); s ∈ ℕ; log → part-index maps Fin D2 → ℕ with values < r(a,b); s ≥ 1; natural logarithm; a, b ranging over naturals < k; reason: part sizes divide by s; same instances
-- source:
--   arXiv:2603.04543v2, Lemma 6.3, p. 36

import Mathlib
import Definitions.hex_9b.hex_02.Def_LinTimeQEC_Gadget

set_option autoImplicit false

namespace LinTimeQEC

open Filter Topology

/-- **Lemma 6.3 (Z-gadget graph)** (arXiv:2603.04543v2, p. 36, restated p. 38), in its
asymptotic reading. Consider a sequence (indexed by `j`) of integers `D1, D2, d1, d1′, d2, k`,
`s ≥ 1` with `D := D1 + D2 → ∞`, `D1 d1 = D2 d1′`, `k ≤ D^0.1 ≤ d1, d1′, d2` and
`d1, d1′, d2 = o(D)`, together with, for all distinct `a, b ∈ [k]`, an integer `r(a,b)` and
partitions `(Y^{a,b}_i)_{i ∈ [r(a,b)]}` of `Y2 = [D2]` and `(Z^{a,b}_i)_{i ∈ [r(a,b)]}` of
`Z2 = [D2]` (given by part-index maps `Yp`, `Zp`) whose parts have sizes in
`[D2/(2s), 2D2/s]`. Then for all large `j` there is a graph `H` on `(Y1, Y2, Z1, Z2)` with
`(Y1, Z2)`, `(Z1, Y2)` `(d1, d1′)`-biregular, `(Y2, Z2)` `(d2, d2)`-biregular and no `Y1 — Z1`
edges, such that

* (expansion from `Y1 ∪ Y2` to `Z2`) for every `μ = o_D(1)` there is `ε = o_D(1)` with
  `|N_{Z2}(A1 ∪ A2)| ≥ (1 − ε)(d1|A1| + d2|A2|)` whenever `d1|A1| + d2|A2| ≤ μ D2`;
* (expansion from `Z1 ∪ Z2` to `Y2`) likewise for `N_{Y2}(B1 ∪ B2)`;
* (spread w.r.t. `Z^{a,b}`) for all `A1 ⊆ Y1`, `A2 ⊆ Y2`, distinct `a, b ∈ [k]` and
  `W ⊆ [r(a,b)]` with `|W| ≥ s log D / min{d1, d2}`,
  `∑_{i ∈ W} |N_{Z2}(A1 ∪ A2) ∩ Z^{a,b}_i| ≤ 64 |W| max((d1|A1| + d2|A2|)/s, log D)`;
* (spread w.r.t. `Y^{a,b}`) likewise for `∑_{i ∈ W} |N_{Y2}(B1 ∪ B2) ∩ Y^{a,b}_i|`. -/
theorem lemma_6_3 (D1 D2 d1 d1' d2 k s : ℕ → ℕ) (r : ℕ → ℕ → ℕ → ℕ)
    (Yp Zp : (j : ℕ) → ℕ → ℕ → Fin (D2 j) → ℕ)
    (hD : Tendsto (fun j => D1 j + D2 j) atTop atTop)
    (hbal : ∀ j, D1 j * d1 j = D2 j * d1' j)
    (hk : ∀ j, (k j : ℝ) ≤ ((D1 j + D2 j : ℕ) : ℝ) ^ (0.1 : ℝ))
    (hd : ∀ j, ((D1 j + D2 j : ℕ) : ℝ) ^ (0.1 : ℝ) ≤ d1 j ∧
      ((D1 j + D2 j : ℕ) : ℝ) ^ (0.1 : ℝ) ≤ d1' j ∧ ((D1 j + D2 j : ℕ) : ℝ) ^ (0.1 : ℝ) ≤ d2 j)
    (ho : Tendsto (fun j => (max (max (d1 j) (d1' j)) (d2 j) : ℝ) / (D1 j + D2 j : ℕ))
      atTop (𝓝 0))
    (hs : ∀ j, 0 < s j)
    (hpart : ∀ j a b, a < k j → b < k j → a ≠ b →
      (∀ y, Yp j a b y < r j a b) ∧ (∀ z, Zp j a b z < r j a b) ∧
      ∀ i < r j a b,
        ((D2 j : ℝ) / (2 * s j) ≤ ((Finset.univ.filter fun y => Yp j a b y = i).card : ℝ) ∧
          ((Finset.univ.filter fun y => Yp j a b y = i).card : ℝ) ≤ 2 * D2 j / s j) ∧
        ((D2 j : ℝ) / (2 * s j) ≤ ((Finset.univ.filter fun z => Zp j a b z = i).card : ℝ) ∧
          ((Finset.univ.filter fun z => Zp j a b z = i).card : ℝ) ≤ 2 * D2 j / s j)) :
    ∃ j0 : ℕ, ∃ H : (j : ℕ) → j0 ≤ j → ZGadget (D1 j) (D2 j) (d1 j) (d1' j) (d2 j),
      (∀ μ : ℕ → ℝ, Tendsto μ atTop (𝓝 0) → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ (j : ℕ) (hj : j0 ≤ j) (A1 : Finset (Fin (D1 j))) (A2 : Finset (Fin (D2 j))),
          (d1 j * A1.card + d2 j * A2.card : ℝ) ≤ μ j * D2 j →
          ((nbrZ2 (H j hj).edges A1 A2).card : ℝ) ≥
            (1 - ε j) * (d1 j * A1.card + d2 j * A2.card)) ∧
      (∀ μ : ℕ → ℝ, Tendsto μ atTop (𝓝 0) → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ (j : ℕ) (hj : j0 ≤ j) (B1 : Finset (Fin (D1 j))) (B2 : Finset (Fin (D2 j))),
          (d1 j * B1.card + d2 j * B2.card : ℝ) ≤ μ j * D2 j →
          ((nbrY2 (H j hj).edges B1 B2).card : ℝ) ≥
            (1 - ε j) * (d1 j * B1.card + d2 j * B2.card)) ∧
      (∀ (j : ℕ) (hj : j0 ≤ j) (a b : ℕ), a < k j → b < k j → a ≠ b →
        ∀ W : Finset ℕ, W ⊆ Finset.range (r j a b) →
          (W.card : ℝ) ≥ s j * Real.log (D1 j + D2 j : ℕ) / (min (d1 j) (d2 j) : ℕ) →
          ∀ (A1 : Finset (Fin (D1 j))) (A2 : Finset (Fin (D2 j))),
            (∑ i ∈ W, ((nbrZ2 (H j hj).edges A1 A2).filter fun z => Zp j a b z = i).card : ℝ) ≤
              64 * W.card * max ((d1 j * A1.card + d2 j * A2.card : ℝ) / s j)
                (Real.log (D1 j + D2 j : ℕ))) ∧
      (∀ (j : ℕ) (hj : j0 ≤ j) (a b : ℕ), a < k j → b < k j → a ≠ b →
        ∀ W : Finset ℕ, W ⊆ Finset.range (r j a b) →
          (W.card : ℝ) ≥ s j * Real.log (D1 j + D2 j : ℕ) / (min (d1 j) (d2 j) : ℕ) →
          ∀ (B1 : Finset (Fin (D1 j))) (B2 : Finset (Fin (D2 j))),
            (∑ i ∈ W, ((nbrY2 (H j hj).edges B1 B2).filter fun y => Yp j a b y = i).card : ℝ) ≤
              64 * W.card * max ((d1 j * B1.card + d2 j * B2.card : ℝ) / s j)
                (Real.log (D1 j + D2 j : ℕ))) := by sorry

end LinTimeQEC
