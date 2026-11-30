-- Prove2me | Theorems.hex_4c.hex_67.Thm_ChenCapacityTerminals_Exact_Trace_region_mass_bound
-- name    : ChenCapacityTerminals.Exact.Trace.region_mass_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:21:27.060327+00:00
-- url     : https://prove2.me/theorems/4c6704bd-1a2c-5698-9736-5a0b42b3fe94
-- title:
--   Trace example: every Lemma 3.1 region at $U=32$ has $b(B)\le5|J\cap B|\le(U/\eta)|J\cap B|$ with $\eta=17/5$
-- statement:
--   This checks the third claim of Lemma 3.1 of the source on its Section 4.1 trace example. Lemma 3.1 states that, in a graph conditioned at rate $\eta$, the region $B$ returned for a group $J$ at threshold $U$ satisfies
--   $$b(B)\le\frac{U}{\eta}\,|J\cap B| .$$
--   In words, "Conditioning bounds the region's size by the number of those members." In the trace example, "After $h$ is pinned, the optimal pairs retain their exact cost ... The final batch tests the 256 remaining labels and returns 17."
--
--   Let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $0$. Use the indegree-plus-one masses $b(a_i)=3$, $b(b_i)=2$, at which $R$ is conditioned at rate $\eta=17/5$ (`ChenCapacityTerminals.Exact.Trace.pinned_conditioning_rate`). For every group $J\subseteq C$, let $B$ be the region returned by one exact oracle call on the Lemma 3.1 network at $U=32$. Then
--   $$
--   b(B)\ \le\ 5\,|J\cap B|\ \le\ \frac{32}{17/5}\,|J\cap B| .
--   $$
--
--   So the Lemma 3.1 mass bound holds with room to spare: each member of $J$ is charged at most the mass $5$ of its pair, against the allowance $U/\eta=160/17$.
--
--   **Formalization Note.** The region is `(O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z` for a lawful exact oracle `O` and a fresh supersink `z`, as in `ChenCapacityTerminals.Exact.Trace.final_batch_group_regions`. The mass is the mission's `mass` with $b(n)=3$ for even labels and $2$ for odd labels.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Lemma 3.1, mass bound b(B) <= (U/eta)|J cap B| (p. 7); Section 1 ('Conditioning bounds the region's size by the number of those members', p. 3); trace example of Section 4.1 (p. 10).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem region_mass_bound (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- for every group J, the region B returned at U = 32 has indegree mass at most 5 per member
    -- of J ∩ B, within the Lemma 3.1 bound (U / η) |J ∩ B| at the conditioning rate η = 17/5
    ∀ J ⊆ C,
      ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
          5 * (J ∩ (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z).card ∧
        ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
          32 / (17 / 5) * (J ∩ (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z).card := by sorry

end ChenCapacityTerminals.Exact.Trace
