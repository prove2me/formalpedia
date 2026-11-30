-- Prove2me | Theorems.hex_ba.hex_37.Thm_LefebvreVariations_kmp_floor_split_uniform_identity
-- name    : LefebvreVariations.kmp_floor_split_uniform_identity
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:49:55.78983+00:00
-- url     : https://prove2.me/theorems/ba3745bd-6cae-5afd-80d2-67a3be4d4b8d
-- title:
--   Lefebvre's variations, No. 343 — on a theme by Chen, Liu, Qin, Schulman, Song, Yao and Zhao: two floor-split uniform variables are uniform and their gaps add up to the difference of the totals
-- statement:
--   Let $B,D\in\mathbb N$, let $\xi$ be uniform on $[0,1)$, and set $Z=\lfloor (B+1)\xi\rfloor$ and $\tilde Z=\lfloor (D+1)\xi\rfloor$. Then $Z$ is uniform on $\{0,\dots,B\}$, $\tilde Z$ is uniform on $\{0,\dots,D\}$, and for every $\xi\in[0,1)$
--   $$
--   |Z-\tilde Z|+\bigl|(B-Z)-(D-\tilde Z)\bigr|=|B-D| .
--   $$
--
--   This is the monotone coupling of the two uniform redistributions used when two Kipnis–Marchioro–Presutti chains with $B$ and $D$ particles on an edge are updated with the same randomness: the two outputs move apart by exactly $|B-D|$ in total. It is the first of the two parts of Lemma 4.9 of the paper "A Tale of Two Walks: From Kac to KMP and Back"; the second part, a coupling with a total-variation bound, is not part of this statement.
--
--   **Formalization Note** `Unif[0,1)` is Lebesgue measure on `[0,1)`; the statement that `Z ∼ Unif{0,…,B}` is written as: for each `z ≤ B` the set `{ξ ∈ [0,1) | ⌊(B+1)ξ⌋₊ = z}` has measure `ofReal (1/(B+1))`, and similarly for `D`. The identity is stated for every `ξ ∈ [0,1)` in `ℤ` with natural floors cast to `ℤ`.
--
--   **Why this is a variation.** This varies KMPMixing.lemma_4_9 on the platform, an open lemma with two parts (arXiv:2609.38044, Lemma 4.9). It is part (i) only, the explicit floor coupling with uniform marginals and the identity (15); part (ii), the existence of a coupling with disagreement probability at most 3h/(L+1), is omitted. The paper's two-line proof (WLOG B>=D, 0<=Z-Z~<=B-D) was read; the statement is the first conjunct of the parent.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Q. Chen, J. Liu, M. Qin, L. J. Schulman, F. Song, P. Yao and M. Zhao, A Tale of Two Walks: From Kac to KMP and Back, arXiv:2609.38044 (preprint, not peer-reviewed; title, authors and date checked on arXiv), Lemma 4.9 (i); the lemma number is taken from the platform's parent statement KMPMixing.lemma_4_9 and the paper's body was not independently read.

import Mathlib

open MeasureTheory

namespace LefebvreVariations

/-- Part (i) of Lemma 4.9 of Chen, Liu, Qin, Schulman, Song, Yao and Zhao (arXiv:2609.38044):
with `ξ` uniform on `[0, 1)`, the variables `⌊(B+1)ξ⌋` and `⌊(D+1)ξ⌋` are uniform on
`{0, …, B}` and `{0, …, D}`, and `|Z - Z̃| + |(B - Z) - (D - Z̃)| = |B - D|` (Eq. (15)).
Part (ii), the coupling bound, is not stated here. -/
theorem kmp_floor_split_uniform_identity (B D : ℕ) :
    (∀ z : ℕ, z ≤ B →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((B : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((B : ℝ) + 1))) ∧
      (∀ z : ℕ, z ≤ D →
        volume {ξ : ℝ | ξ ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊((D : ℝ) + 1) * ξ⌋₊ = z} =
          ENNReal.ofReal (1 / ((D : ℝ) + 1))) ∧
      ∀ ξ ∈ Set.Ico (0 : ℝ) 1,
        |((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)| +
          |((B : ℤ) - ((⌊((B : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ)) -
            ((D : ℤ) - ((⌊((D : ℝ) + 1) * ξ⌋₊ : ℕ) : ℤ))| =
          |(B : ℤ) - (D : ℤ)| := by
  sorry

end LefebvreVariations
