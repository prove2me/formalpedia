-- Prove2me | Theorems.hex_69.hex_e2.Thm_ExactKMeans_ProductReduction_lemma_22_points
-- name    : ExactKMeans.ProductReduction.lemma_22_points
-- status  : Proved
-- author  : @milia
-- created : 2026-12-01T15:22:30.990862+00:00
-- url     : https://prove2.me/theorems/69e21d10-4fa6-5b7a-950e-ccc1159d381b
-- title:
--   Adjacency and balance points have norm at most N^3+1 (Lemma 22)
-- statement:
--   Under the Section 5 normalization, let $a,b\ge1$, $ab\ge2$, and let every color class have the same odd size $t\ge3$; $N=abt$. All construction constants and point families are those of Definitions 3–5 and equations (7)–(20).
--
--   Every adjacency point and every balance point has Euclidean norm at most $N^3+1$: for every normalized graph $G$ and every $x\in X_{\mathrm{adj}}\cup X_{\mathrm{bal}}$, $\|x\|\le N^3+1$.
--
--   This is the size bound on the non-selector points used in the proof of Lemma 22 (Distance to reference centers), where an optimal center is compared with the mean of its selector points.
--
--   Differences from the source:
--   - encoding: an implicit size estimate in the proof → an explicit norm bound $N^3+1$ for every listed adjacency and balance point; reason: the proof only needs some polynomial bound, and this one follows from Lemma 17's key bound and Lemma 19's balance bound
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 22, printed p. 53 (PDF 54): size of the non-selector points

import Definitions.hex_7f.hex_c6.Def_ExactKMeans_ProductReduction_Construction

open scoped BigOperators Classical
open Finset

namespace ExactKMeans.ProductReduction

theorem lemma_22_points : ∀ (p : Parameters) (G : NormalGraph p),
    ∀ x ∈ adjacencyPoints p G ++ balancePoints p, ‖x‖ ≤ (p.N : ℝ) ^ 3 + 1 := by
  sorry

end ExactKMeans.ProductReduction
