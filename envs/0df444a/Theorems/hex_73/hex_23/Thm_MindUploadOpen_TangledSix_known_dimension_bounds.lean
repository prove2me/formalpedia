-- Prove2me | Theorems.hex_73.hex_23.Thm_MindUploadOpen_TangledSix_known_dimension_bounds
-- name    : MindUploadOpen.TangledSix.known_dimension_bounds
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T08:16:41.765308+00:00
-- url     : https://prove2.me/theorems/7323bd34-c949-5bff-bf20-aacbafba059c
-- title:
--   Consequence of Proposition 8.3 and Corollary 8.9 — the minimum open dimension is 4 or 5
-- statement:
--   The specified 21-word code T6 has an open convex realization in dimension 5, and has no open convex realization in any natural-number dimension below 4.
-- source:
--   R. Amzi Jeffs, Embedding Dimension Phenomena in Intersection Complete Codes, arXiv:1909.13406v2 (2021-11-16), https://arxiv.org/pdf/1909.13406v2 . Consequence at n=5 of Proposition 8.3 (t_n <= t_(n+1) <= t_n+1) and Corollary 8.9 (t_5=4). The bound is also the premise of thesis Question 7.3.4. This is a known derived bound, not a new research conjecture.

import Definitions.hex_18.hex_9f.Def_MOP_TangledSix

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SimplicialLift
open MindUploadOpen.TangledSix

theorem MindUploadOpen.TangledSix.known_dimension_bounds :
    OpenConvexIn 12 5 sixCode ∧
      ∀ d : ℕ, d < 4 → ¬ OpenConvexIn 12 d sixCode := by
  sorry
