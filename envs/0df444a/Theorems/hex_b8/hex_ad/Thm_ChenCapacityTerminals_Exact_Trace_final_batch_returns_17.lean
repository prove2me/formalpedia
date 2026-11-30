-- Prove2me | Theorems.hex_b8.hex_ad.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_returns_17
-- name    : ChenCapacityTerminals.Exact.Trace.final_batch_returns_17
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:21.987251+00:00
-- url     : https://prove2.me/theorems/b8add5e3-80b2-5d5e-9218-988441043967
-- title:
--   Trace example, final batch leaf: for the label $a_i$ the Lemma 3.1 region is $\{a_i,b_i\}$, a minimum side of value $17<U$
-- statement:
--   This is the end of the Section 4.1 trace example of the source: "After $h$ is pinned, the optimal pairs retain their exact cost. ... The final batch tests the 256 remaining labels and returns 17." In the recursion of Theorem 3.2 a single-label group is a leaf. Its Lemma 3.1 region contains a minimum sink side for the label, and a value below $U$ is reported.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $q=0$. Let $z\ge2P+2$ be a fresh supersink and fix a pair index $i$. Then:
--   1. the Lemma 3.1 oracle call for the single label $J=\{a_i\}$ at threshold $U=2L=32$ returns the region $\{a_i,b_i\}$ (once $z$ is removed);
--   2. $\{a_i,b_i\}$ is a minimum $q$-to-$a_i$ sink side of the pinned graph $R$;
--   3. its value is
--   $$
--   f_R(\{a_i,b_i\})=17<32=U .
--   $$
--
--   So each leaf of the final batch at an $a$-label reports a cut of value $17$, the optimum.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork R {a_i} 32 z`. $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`, and $R$ is written as in `ChenCapacityTerminals.Exact.Trace.final_batch_region`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'After h is pinned, the optimal pairs retain their exact cost ... The final batch tests the 256 remaining labels and returns 17'; Lemma 3.1 (claim 2) and Theorem 3.2 recursion.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem final_batch_returns_17 (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) (i : Fin P) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- a leaf of the final batch: the Lemma 3.1 oracle call for the single label a_i at U = 32
    -- returns the region {a_i, b_i} ...
    (O ⟨enclosureNetwork R {2 + 2 * (i : ℕ)} 32 z, 0, z⟩).shore.erase z =
      {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
    -- ... which is a minimum q-to-a_i sink side of the pinned graph, of value 17 < U
    OptimalPair R 0 (2 + 2 * (i : ℕ)) {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
    cut R {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17 := by sorry

end ChenCapacityTerminals.Exact.Trace
