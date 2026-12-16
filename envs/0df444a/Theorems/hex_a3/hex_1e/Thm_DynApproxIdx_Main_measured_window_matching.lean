-- Prove2me | Theorems.hex_a3.hex_1e.Thm_DynApproxIdx_Main_measured_window_matching
-- name    : DynApproxIdx.Main.measured_window_matching
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-15T23:36:02.579123+00:00
-- url     : https://prove2.me/theorems/a31ec5bf-fc3d-508d-a5a7-3be4471e0030
-- title:
--   Physical matching on a short text window from two independent measured parse directories
-- statement:
--   Let $P$ and $T$ have lengths $m$ and $n$, with $k<m$ and $n\le m+3k$. Their measured sequence directories follow the same parsing passes and use a shared vocabulary, with terminal sequences of length at most one. Under the register, separation and word-size conditions of the interface, the two directories yield a paired representation for the compiled short-window matcher. If $m,n\le 4s$ and the number of passes is at most $C\lceil\log_2(s+1)\rceil$, then the number of paired rows and both tree depths in each row are at most $\max(6,C)\lceil\log_2(s+1)\rceil$.
--
--   The matcher works at arbitrary program and directory addresses. It produces a correct answer for any of the four query kinds, returns to the specified address with empty input and leaves memory outside the permitted workspace unchanged. Its execution makes no coin draws and never completes prematurely. The number of additional nonzero cells at each intermediate step is bounded by the elapsed time.
--
--   For $2^k\le s$, $k\ge1$, $c\ge3$, $L=\log_2 s$ and $F=c^kL^k/k!$, a preparation costing $A(F+m)L^e$ followed by this matcher fits $B(F+q_i)L^{\max(e,5)}$ steps for a uniform $B\ge A$. The analogous space bound $BsFL^{\max(e,5)}$ includes the reserved low memory and the matcher. The space estimate also holds if the preparation has no time guarantee.
-- source:
--   Short-window branch for DynApproxIdx.Main.private_index_service (https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b) in Dynamic Approximate Text Indexing. Uses the mission's native_exact_short_window_reporting, native_emit_buffered_query_answer, native_command_link and measured sequence representations. The movable layout, pairing argument and cost analysis are auxiliary results for the reduction.

import Definitions.hex_90.hex_62.Def_DynApproxIdx_Main_RelocatableWindow

namespace DynApproxIdx.Main

theorem measured_window_matching : RelocatableWindow.Spec := by sorry

end DynApproxIdx.Main
