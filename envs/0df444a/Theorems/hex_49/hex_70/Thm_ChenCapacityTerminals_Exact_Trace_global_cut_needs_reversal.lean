-- Prove2me | Theorems.hex_49.hex_70.Thm_ChenCapacityTerminals_Exact_Trace_global_cut_needs_reversal
-- name    : ChenCapacityTerminals.Exact.Trace.global_cut_needs_reversal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:38:02.12356+00:00
-- url     : https://prove2.me/theorems/4970a8ed-27db-5f2d-96bd-4639f838e635
-- title:
--   On the trace graph, rooted cuts cost $\ge17$, but the reversal's $r$-$h$ answer, complemented, is a global minimum of value 0
-- statement:
--   This illustrates the global reduction of Section 4 of the source on the graph of its Section 4.1 trace example. The reduction reads: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. Every directed cut either has its sink side excluding $r$ in the original graph or has its complementary sink side excluding $r$ in the reversal. Reversing the second result back and taking the cheaper candidate gives a global minimum cut."
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P\ge1$ pairs: root $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$. Its arcs are $r\to h$ (87), $r\to a_i$ (17), $a_i\rightleftarrows b_i$ (101), and a unit arc from every pair vertex to $h$. The vertex $h$ has no outgoing capacity. Let $Y$ be the oracle's answer to the query $(G^{\mathrm{rev}},r,h)$. Then:
--   1. every rooted sink side of $G$ costs at least $17$;
--   2. the complement $V\setminus Y$ contains the root;
--   3. $V\setminus Y$ is a global minimum cut of $G$, of value
--   $$
--   f\bigl(V\setminus Y\bigr)=0 .
--   $$
--
--   So the global optimum is invisible to the rooted computation on $G$, since its sink side contains $r$. It is found by the rooted computation on the reversal, complemented back.
--
--   **Formalization Note.** $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`, and the reversal is `reverseNetwork`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, p. 9: 'For a global cut, run the rooted algorithm on G and G^rev with the same arbitrary root ... Reversing the second result back and taking the cheaper candidate gives a global minimum cut'; graph of the Section 4.1 trace example.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem global_cut_needs_reversal (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) (hP : 0 < P) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- the oracle's r-to-h shore in the reversal, complemented back
    let Y : Finset ℕ := (O ⟨reverseNetwork G, 0, 1⟩).shore
    -- every rooted sink side of G costs at least 17 ...
    (∀ X, RootSide G 0 X → 17 ≤ cut G X) ∧
    -- ... but the complement of the reversal's answer is a global minimum cut of value 0,
    -- whose sink side contains the root
    0 ∈ G.vertices \ Y ∧ cut G (G.vertices \ Y) = 0 ∧ OptimalGlobal G (G.vertices \ Y) := by sorry

end ChenCapacityTerminals.Exact.Trace
