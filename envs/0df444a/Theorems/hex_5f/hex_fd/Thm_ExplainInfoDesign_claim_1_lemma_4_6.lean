-- Prove2me | Theorems.hex_5f.hex_fd.Thm_ExplainInfoDesign_claim_1_lemma_4_6
-- name    : ExplainInfoDesign.claim_1_lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:39.194834+00:00
-- url     : https://prove2.me/theorems/5ffd6911-4d1d-533d-8777-f3de0dd5a6d0
-- title:
--   Claim 1 (proof of Lemma 4.6) — Vol(Z_i) ≥ Vol(⋃_{j≤i} P^1_j)/((m+1)^m (x+1)^m)
-- statement:
--   **Claim (1)** in the proof of Lemma 4.6. For the greedy construction run with $x\ge0$ on the centroids $\mu^j\in[0,1/2]^m$ of convex parts $P^1_j\subseteq[0,1]^m$ of positive volume ($j=1,\dots,n$, in the fixed order), every $i\le n$ has
--   $$\mathrm{Vol}(Z_i)\ge\frac1{(m+1)^m(x+1)^m}\mathrm{Vol}\Big(\bigcup_{j=1}^iP^1_j\Big).$$
--
--   Differences from the source:
--   - generalization: P^1_j the parts of a K-convex partition (pairwise non-overlapping) → any convex P^1_j ⊆ [0,1]^m of positive volume, not necessarily non-overlapping; reason: the proof of (1) uses only Lemma C.1 for each part and the greedy construction; the paper's parts are one instance
--   - reading: p^i the farthest point from 0 on the ray from the origin to μ^i lying in Z_{i−1} → p^i = t* μ^i with t* = sup {t ∈ [0, 1] : t μ^i ∈ Z_{i−1}} (the segment from 0 to μ^i); reason: the proof uses that the new rectangle is disjoint from Z_{i−1} except at the boundary and that 2μ^i − p^i = (1 + 2y) p^i (p. 39), which need p^i between 0 and μ^i; beyond μ^i the corner 2μ^i − p^i can leave the orthant
--   - encoding: indices j = 1, …, n → 0-based indices j < n (P 0 = P^1_1, μ 0 = μ^1); reason: the same construction
--   - encoding: centroids of convex partition parts → centroids of explicitly positive-volume parts; reason: the centroid is normalized by volume, while zero-volume parts contribute neither volume nor utility and may be omitted
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Claim 1 (proof of Lemma 4.6), p. 38 (PDF 39)

import Mathlib
import Definitions.hex_04.hex_22.Def_ExplainInfoDesign_Centroid
import Definitions.hex_2b.hex_b5.Def_ExplainInfoDesign_Greedy
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Claim 1 (proof of Lemma 4.6)** (arXiv:2508.14196v4, p. 38). For the greedy construction of
p. 37 run with parameter `x ≥ 0` on the centroids `μ^j ∈ [0, 1/2]^m` of convex parts
`P^1_j ⊆ [0, 1]^m` of positive volume (`j = 1, …, n`, in the fixed order), every `i ≤ n` has
`Vol(Z_i) ≥ Vol(⋃_{j ≤ i} P^1_j) / ((m + 1)^m (x + 1)^m)`.

**Formalization Note.** Indices are 0-based (`P 0 = P^1_1`, `μ 0 = μ^1`). The parts need not be
pairwise non-overlapping here (the proof does not use it). -/
theorem claim_1_lemma_4_6 (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (P : ℕ → Set (Fin m → ℝ))
    (hconv : ∀ j < n, Convex ℝ (P j)) (hsub : ∀ j < n, P j ⊆ cube m)
    (hvol : ∀ j < n, 0 < volume (P j)) (μ : ℕ → (Fin m → ℝ))
    (hμ : ∀ j < n, μ j = centroid (P j)) (horth : ∀ j < n, μ j ∈ Icc 0 (fun _ => 1 / 2))
    (x : ℝ) (hx : 0 ≤ x) :
    ∀ i ≤ n, volume.real (⋃ (j : ℕ) (_ : j < i), P j) / (((m : ℝ) + 1) ^ m * (x + 1) ^ m) ≤
      volume.real (greedyZ x μ i) := by sorry

end ExplainInfoDesign
