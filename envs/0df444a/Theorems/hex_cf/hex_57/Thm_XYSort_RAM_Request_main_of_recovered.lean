-- Prove2me | Theorems.hex_cf.hex_57.Thm_XYSort_RAM_Request_main_of_recovered
-- name    : XYSort.RAM.Request.main_of_recovered
-- status  : Proved
-- author  : @orz
-- created : 2026-12-16T09:47:46.274629+00:00
-- url     : https://prove2.me/theorems/cf574827-b755-5b21-b89f-890edd51d323
-- title:
--   From recovered pivots and gaps to the $X+Y$ sorting theorem
-- statement:
--   In the problem of fitting a sampled order, suppose a fixed clock-compatible program starts from the recovered pivot list, marked gaps, forest data and independent block-sampling words. Assume it constructs a bounded integer model within the stated loss and memory limits in $O(n^2\log\log n)$ time, except on an $O(n^{-5})$ fraction of its tapes.
--
--   Let $T$ be the running time and let $b(n)=n^2(1+\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor)$. Under this hypothesis a single Las Vegas word program sorts the $n^2$ indexed sums, with repetitions, for every pair of length-$n$ real lists. For some fixed $C>0$ and all sufficiently large $n$, uniformly over both inputs,
--
--   $$
--   \mathbb E[T]\le Cb(n),\qquad \Pr[T>Cb(n)]\le Cn^{-5}.
--   $$
--
--   This reduces sorting to the part of the numerical construction that follows pivot selection.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, pp. 1 and 6–13, Theorem 1.1 and Sections 4–5. The statement records an intermediate step of the formal proof.

import Definitions.hex_3e.hex_05.Def_XYSortCore

namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
open Endpt
theorem main_of_recovered (impl : ∃ body d f e, FitsRecovered body d f e) :
    ∃ P : Program, lasVegas P ∧
      ∃ C n₀ : ℕ, 0 < C ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∀ X Y : Fin n → ℝ,
          meanAtMost P X Y (C * budget n) ∧
          tailProb P X Y (C * budget n) * (n : ℝ)^5 ≤ (C : ℝ) := by sorry
end XYSort.RAM.Request
