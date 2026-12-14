-- Prove2me | Theorems.hex_61.hex_c2.Thm_DynApproxIdx_Main_native_fallback_window_capacity
-- name    : DynApproxIdx.Main.native_fallback_window_capacity
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:32:02.542053+00:00
-- url     : https://prove2.me/theorems/61c26a82-8627-5db3-9d59-80e09c91c385
-- title:
--   Fallback address capacity for every restricted workload
-- statement:
--   Let $k\ge1$ and let $\sigma$ be a restricted sequence at scale $s$. Define
--   $$U=16384s^2,\quad M=\operatorname{maxLen}(k,\sigma)+k+1,\quad N=|\sigma|.$$
--   The inverse vocabulary, two buffers and the search workspace fit in the word universe. An allocation cursor starting at $250000s^2$ has room for the remaining edits at every prefix that respects the per-edit growth bound. The buffer length is at most $5s$, and both logarithmic allocation factors have explicit bounds in terms of $s$.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_fc.hex_9c.Def_DynApproxIdx_Main_NativeFallbackWindowCapacity

namespace DynApproxIdx.Main

theorem native_fallback_window_capacity : NativeFallbackWindowCapacity.Spec := by sorry

end DynApproxIdx.Main
