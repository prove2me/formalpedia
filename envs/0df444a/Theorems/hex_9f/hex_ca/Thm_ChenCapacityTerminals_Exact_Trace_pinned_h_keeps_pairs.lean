-- Prove2me | Theorems.hex_9f.hex_ca.Thm_ChenCapacityTerminals_Exact_Trace_pinned_h_keeps_pairs
-- name    : ChenCapacityTerminals.Exact.Trace.pinned_h_keeps_pairs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:54:52.044024+00:00
-- url     : https://prove2.me/theorems/9fca4dfa-e531-4988-8fca-fa11314660c6
-- title:
--   Trace example after pinning $h$: pairs keep cost 17, and the oracle returns an original optimum
-- statement:
--   This is the second half of the Section 4.1 trace example of the source: "After $h$ is pinned, the optimal pairs retain their exact cost. In this implementation the intermediate levels add no new terminal. The final batch tests the 256 remaining labels and returns 17." It also illustrates the sentence from the proof of Theorem 1.1: "every admissible side in the contraction is an original rooted side."
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$. Pin $h$: put $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root. That is, $R$ has vertex set $C\cup\{r\}$, keeps the arcs with head in $C$, and redirects tails outside $C$ to $r$. Then:
--   1. $R$ is valid;
--   2. for every $i$, the pair $\{a_i,b_i\}$ is an optimal rooted sink side of $R$, still of value 17;
--   3. for every pair label $t\in\{a_i,b_i\}$, the oracle's answer $X$ to the query $(R,r,t)$ satisfies
--   $$
--   f_R(X)=f_G(X)=17,
--   $$
--   and $X$ is an optimal rooted sink side of the original graph $G$.
--
--   So once the missed terminal $h$ is pinned, a single query to any remaining pair label recovers a true minimum rooted cut of $G$.
--
--   **Formalization Note.** $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`, and $R$ is written exactly as the contraction in `ChenCapacityTerminals.Exact.redirect_restriction`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'After h is pinned, the optimal pairs retain their exact cost ... The final batch tests the 256 remaining labels and returns 17'; proof of Theorem 1.1: 'every admissible side in the contraction is an original rooted side'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem pinned_h_keeps_pairs (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    R.Valid ∧
    -- after h is pinned, every pair keeps its exact cost 17 and is an optimal rooted side ...
    (∀ i : Fin P, OptimalRoot R 0 {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} ∧
      cut R {2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} = 17) ∧
    -- ... and the oracle's answer to any pair label in the contraction costs 17 and is an
    -- optimal rooted sink side of the original graph
    (∀ i : Fin P, ∀ t ∈ ({2 + 2 * (i : ℕ), 3 + 2 * (i : ℕ)} : Finset ℕ),
      cut R (O ⟨R, 0, t⟩).shore = 17 ∧ cut G (O ⟨R, 0, t⟩).shore = 17 ∧
      OptimalRoot G 0 (O ⟨R, 0, t⟩).shore) := by sorry

end ChenCapacityTerminals.Exact.Trace
