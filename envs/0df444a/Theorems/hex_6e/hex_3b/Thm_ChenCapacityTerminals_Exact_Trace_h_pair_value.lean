-- Prove2me | Theorems.hex_6e.hex_3b.Thm_ChenCapacityTerminals_Exact_Trace_h_pair_value
-- name    : ChenCapacityTerminals.Exact.Trace.h_pair_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:09.241777+00:00
-- url     : https://prove2.me/theorems/6e3bfc4a-69c3-5280-85ca-2f7a698fccf3
-- title:
--   Section 4.1 example: the terminal $h$ has pair value $87+2P$ ($=343$), attained by $\{h\}$
-- statement:
--   This is the initial-probe computation in the Section 4.1 example "Tracing a missed optimum through the schedule". The graph is `CCT_TraceExample`: root $r$, vertex $h$, and $P$ pairs $(a_i,b_i)$, with $r\to h$ of capacity $87$, $r\to a_i$ of capacity $17$, both arcs between $a_i,b_i$ of capacity $101$, and unit arcs from every pair vertex to $h$.
--
--   The pair value of the terminal $h$ is $87+2P$, which is $343$ for $P=128$:
--
--   1. every rooted sink side $X\ni h$ (avoiding $r$) has entering capacity at least $87+2P$;
--   2. the singleton $\{h\}$ attains it.
--
--   In the paper: "In the reference computation at $L=16$, parameter $d_0=17$, the only initial terminal is $h$. Its pair cut has value 343: the singleton $\{h\}$ has this cost, including a whole pair saves two incoming units at $h$ but costs seventeen at $r$, and splitting a pair is still more expensive. The initial incumbent stays at 118."
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, paragraph 'Tracing a missed optimum through the schedule': 'Its pair cut has value 343: the singleton {h} has this cost, including a whole pair saves two incoming units at h but costs seventeen at r, and splitting a pair is still more expensive.'

import Definitions.hex_16.hex_3f.Def_CCT_TraceExample
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Trace

theorem h_pair_value (P : ℕ) :
    -- every rooted sink side containing h pays at least 87 + 2P ...
    (∀ X : Finset (TV P), .inl false ∉ X → .inl true ∈ X → 87 + 2 * P ≤ enter X) ∧
    -- ... and {h} attains it, so the pair value of h is 87 + 2P (343 for P = 128)
    enter ({.inl true} : Finset (TV P)) = 87 + 2 * P := by sorry

end ChenCapacityTerminals.Exact.Trace
