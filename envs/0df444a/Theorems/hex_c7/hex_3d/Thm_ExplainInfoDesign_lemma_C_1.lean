-- Prove2me | Theorems.hex_c7.hex_3d.Thm_ExplainInfoDesign_lemma_C_1
-- name    : ExplainInfoDesign.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:43.991834+00:00
-- url     : https://prove2.me/theorems/c73da620-266e-512a-85d1-60fa5fff6b34
-- title:
--   Lemma C.1 — every point of a convex S ⊆ [0,1]^m has p_k ≤ (m+1)µ_k
-- statement:
--   **Lemma C.1.** Let $S\subseteq[0,1]^m$ be a convex set with centroid $\mu$. For any coordinate $k\in[m]$, $\max_{p\in S}p_k\le(m+1)\mu_k$.
--
--   Formally: $S$ convex, $S\subseteq[0,1]^m$, of positive volume, and every $p\in S$ has $p_k\le(m+1)\mu_k$.
--
--   Differences from the source:
--   - reading: max_{p∈S} p_k ≤ (m+1) μ_k → every p ∈ S has p_k ≤ (m+1) μ_k; reason: the same bound; the maximum need not be attained when S is not closed
--   - encoding: S has a centroid → 0 < Vol(S); reason: the centroid Vol(S)^{-1} ∫_S x dx is defined only for positive volume; S ⊆ [0,1]^m makes the volume finite
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma C.1, p. 36 (PDF 37)

import Mathlib
import Definitions.hex_04.hex_22.Def_ExplainInfoDesign_Centroid
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma C.1** (arXiv:2508.14196v4, p. 36). Let `S ⊆ [0, 1]^m` be a convex set with centroid
`μ`. For any coordinate `k ∈ [m]`, `max_{p ∈ S} p_k ≤ (m + 1) μ_k`.

**Formalization Note.** `S` has positive volume (so that its centroid is defined); the maximum
is read as "every `p ∈ S` has `p_k ≤ (m + 1) μ_k`", which is the same bound and does not need
`S` closed. -/
theorem lemma_C_1 (m : ℕ) (S : Set (Fin m → ℝ)) (hS : Convex ℝ S) (hSc : S ⊆ cube m)
    (hvol : 0 < volume S) : ∀ p ∈ S, ∀ k : Fin m, p k ≤ ((m : ℝ) + 1) * centroid S k := by sorry

end ExplainInfoDesign
