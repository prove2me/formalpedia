-- Prove2me | Theorems.hex_49.hex_5c.Thm_ChenCapacityTerminals_Exact_Trace_pinned_flow_certificate
-- name    : ChenCapacityTerminals.Exact.Trace.pinned_flow_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:01:10.242761+00:00
-- url     : https://prove2.me/theorems/495c549a-c097-517c-a6dd-2e98edb1d5e7
-- title:
--   Trace example: an explicit root flow (17 into $a_i$, $34/5$ on to $b_i$) delivers $\tfrac{17}{5}b(v)$ to every remaining vertex
-- statement:
--   This exhibits, on the Section 4.1 trace example of the source, the flow that certifies conditioning after pinning. Corollary 2.4 calls it "an independently checkable flow certificate". Section 4 states the test: "Attach a supersink and add an arc of capacity $\eta_d b(v)$ from each nonroot $v$ to it. A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set."
--
--   Let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $0$. Use the indegree-plus-one masses $b(a_i)=3$, $b(b_i)=2$. Define the flow $g$ by:
--   - $g(0,a_i)=17$;
--   - $g(a_i,b_i)=34/5$;
--   - $g=0$ elsewhere.
--
--   Then:
--   1. $0\le g(u,v)\le c_R(u,v)$ for all $u,v$, where $c_R(u,v)$ is the total capacity of the arcs from $u$ to $v$ in $R$;
--   2. every remaining vertex $v$ receives net inflow exactly $\tfrac{17}{5}b(v)$:
--   $$
--   \sum_u g(u,v)-\sum_w g(v,w)=\tfrac{17}{5}\,b(v),
--   $$
--   which is $51/5$ at each $a_i$ and $34/5$ at each $b_i$.
--
--   So the root flow saturates every supersink arc of the conditioning test at rate $17/5$, the exact rate of `ChenCapacityTerminals.Exact.Trace.pinned_conditioning_rate`.
--
--   **Formalization Note.** The pair capacity $c_R(u,v)$ is `weight R {u} {v}`, as in `ChenCapacityTerminals.Exact.Cond.conditioned_iff_root_flow`. $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Corollary 2.4 'An independently checkable flow certificate' (p. 6); Section 4, conditioning test after Corollary 4.1 (p. 9: 'A single flow from the contracted root saturates all these arcs if and only if (3) holds'); trace example of Section 4.1 (p. 10).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem pinned_flow_certificate (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root 0; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- indegree-plus-one masses: 3 at a_i (even labels), 2 at b_i (odd labels)
    let bm : ℕ → ℕ := fun n => if n % 2 = 0 then 3 else 2
    -- the certificate: the root sends 17 into each a_i, and a_i forwards 34/5 to b_i
    let g : ℕ → ℕ → ℝ := fun u v =>
      if u = 0 ∧ v ∈ C ∧ v % 2 = 0 then 17 else if u ∈ C ∧ u % 2 = 0 ∧ v = u + 1 then 34 / 5 else 0
    -- it respects the pair capacities of the pinned graph ...
    (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
    -- ... and delivers exactly (17/5) b(v) to every remaining vertex
    ∀ v ∈ R.vertices \ {0},
      (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = 17 / 5 * bm v := by sorry

end ChenCapacityTerminals.Exact.Trace
