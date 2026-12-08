-- Prove2me | Theorems.hex_ab.hex_e8.Thm_Prove2MeRadialDirichlet_positive_kernel
-- name    : Prove2MeRadialDirichlet.positive_kernel
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:38:08.76779+00:00
-- url     : https://prove2.me/theorems/abe83bbe-13a1-587d-8e95-e5c61525828e
-- title:
--   Strict positivity for all positive radii and the continuous value at zero
-- statement:
--   The normalized radial Dirichlet kernel is strictly positive at every positive real x and tends to zero as x approaches zero from above. [Original source](https://arxiv.org/pdf/2306.05824v4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/roos-seiringer-kernel/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/roos-seiringer-kernel/ROOT_REVIEW.md)
-- source:
--   Barbara Roos and Robert Seiringer, BCS Critical Temperature on Half-Spaces, §5 after Lemma 5.1, https://arxiv.org/pdf/2306.05824v4

import Definitions.hex_50.hex_4c.Def_Prove2MeRadialDirichlet

open Prove2MeRadialDirichlet

open scoped BigOperators

theorem Prove2MeRadialDirichlet.positive_kernel  :
    (∀ x : ℝ, 0 < x → 0 < radialKernel x) ∧
    Filter.Tendsto radialKernel (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
