-- Prove2me | Theorems.hex_a7.hex_67.Thm_BNSNoisyChannel_local_max_global
-- name    : BNSNoisyChannel.local_max_global
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:45.013873+00:00
-- url     : https://prove2.me/theorems/a7678ca1-438b-580c-b0c0-faf4a7747372
-- title:
--   Appendix B — a local maximum of a concave function on a convex set is a global maximum
-- statement:
--   Let $f$ be a concave real function on a convex subset $S$ of a real topological vector space, and let $x\in S$ be a local maximum of $f$ on $S$. Then $f(t)\le f(x)$ for every $t\in S$.
--
--   Differences from the source:
--   - reading: 'a convex set S ... subset of a vector space', 'a local maximum' → a subset of a real topological vector space (topological additive group, continuous scalar multiplication), IsLocalMaxOn f S x; reason: 'local maximum' needs a topology compatible with the segments the proof uses; ConcaveOn includes convexity of S
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Local maximum is a global maximum (Appendix B), p. 25

import Mathlib

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Appendix B, "Local maximum is a global maximum", p. 25: if `f` is a concave real function on
a convex set `S` (Mathlib's `ConcaveOn ℝ S f` includes convexity of `S`) of a real topological
vector space and `x ∈ S` is a local maximum of `f` on `S`, then `f t ≤ f x` for every `t ∈ S`. -/
theorem local_max_global {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {S : Set E} {f : E → ℝ}
    (hf : ConcaveOn ℝ S f) {x : E} (hx : x ∈ S) (hmax : IsLocalMaxOn f S x) :
    ∀ t ∈ S, f t ≤ f x := by sorry

end BNSNoisyChannel
