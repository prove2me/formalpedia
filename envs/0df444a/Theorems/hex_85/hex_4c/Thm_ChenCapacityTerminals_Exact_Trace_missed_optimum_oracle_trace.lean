-- Prove2me | Theorems.hex_85.hex_4c.Thm_ChenCapacityTerminals_Exact_Trace_missed_optimum_oracle_trace
-- name    : ChenCapacityTerminals.Exact.Trace.missed_optimum_oracle_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:51:26.02175+00:00
-- url     : https://prove2.me/theorems/854c9f9a-e322-5d88-bac2-ad3126aef568
-- title:
--   Trace example through the oracle: the $r$-$h$ query costs $87+2P$; every pair-vertex query returns the optimum 17
-- statement:
--   This runs the Section 4.1 trace example of the source through the exact fixed-pair oracle. The source says: "In the reference computation at $L=16$, parameter $d_0=17$, the only initial terminal is $h$. Its pair cut has value 343 ... After $h$ is pinned, the optimal pairs retain their exact cost ... The final batch tests the 256 remaining labels and returns 17. The example illustrates correctness with tie choices and an initially missed optimum."
--
--   Let $O$ be any lawful exact oracle. Take the trace network $G$ with $P$ pairs: root $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - both arcs between $a_i$ and $b_i$ of capacity 101;
--   - a unit arc from every pair vertex to $h$.
--
--   Then:
--   1. the shore returned for the query $(G,r,h)$ costs
--   $$
--   f\bigl(O(G,r,h)\bigr)=87+2P,
--   $$
--   which is 343 when $P=128$;
--   2. for every pair vertex $t\in\{a_i,b_i\}$, the shore returned for $(G,r,t)$ costs $17=\lambda$ and is an optimal rooted sink side.
--
--   So whatever ties the oracle breaks, the first terminal misses the optimum, and any later query to a pair label recovers it exactly.
--
--   **Formalization Note.** $G$ is the complete arc-record network of the platform capacity function `Trace.cap`, exactly as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'the only initial terminal is h. Its pair cut has value 343 ... The final batch tests the 256 remaining labels and returns 17.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem missed_optimum_oracle_trace (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- the initial terminal h: the oracle's r-to-h shore costs 87 + 2P (343 for P = 128) ...
    cut G (O ⟨G, 0, 1⟩).shore = 87 + 2 * P ∧
    -- ... while every query to a pair vertex returns the rooted optimum 17,
    -- and the returned shore is an optimal rooted sink side
    (∀ i : Fin P, ∀ t ∈ ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ),
      cut G (O ⟨G, 0, t⟩).shore = 17 ∧ OptimalRoot G 0 (O ⟨G, 0, t⟩).shore) := by sorry

end ChenCapacityTerminals.Exact.Trace
