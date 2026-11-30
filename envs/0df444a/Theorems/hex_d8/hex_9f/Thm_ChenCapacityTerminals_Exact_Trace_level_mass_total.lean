-- Prove2me | Theorems.hex_d8.hex_9f.Thm_ChenCapacityTerminals_Exact_Trace_level_mass_total
-- name    : ChenCapacityTerminals.Exact.Trace.level_mass_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:30.230386+00:00
-- url     : https://prove2.me/theorems/d89f7a23-359e-5b30-97f9-0183c54f7c49
-- title:
--   Trace example: region masses total at most $5|\bigcup\mathcal F|$ per level and $5D|J_0|$ over $D$ levels
-- statement:
--   This carries out, on the Section 4.1 trace example of the source, the size accounting of Theorem 3.2 level by level. The proof of Theorem 3.2 bounds each region's mass by Lemma 3.1, $b(B)\le(U/\eta)|J\cap B|$. The introduction explains: "Their active terminal labels are disjoint, so the region-size bounds add across a level." With logarithmically many levels, the total is the per-level bound times the depth.
--
--   Let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $0$. Use the masses $b(a_i)=3$, $b(b_i)=2$, and write $B_J$ for the region returned by the Lemma 3.1 oracle call for the group $J$ at $U=32$. Then:
--   1. **one level:** for every family $\mathcal F$ of pairwise disjoint groups $J\subseteq C$,
--   $$
--   \sum_{J\in\mathcal F}b(B_J)\ \le\ 5\,\Bigl|\bigcup\mathcal F\Bigr| ;
--   $$
--   2. **a whole recursion:** if $J_0\subseteq C$ and the levels $\mathcal F_0,\dots,\mathcal F_{D-1}$ are each a family of pairwise disjoint subgroups of $J_0$, then
--   $$
--   \sum_{i<D}\ \sum_{J\in\mathcal F_i}b(B_J)\ \le\ 5\,D\,|J_0| .
--   $$
--
--   With $D=O(\log|J_0|)$ levels of halving, this is the $O(|J_0|\log|J_0|)$ total region mass that Theorem 3.2 charges for one batch.
--
--   **Formalization Note.** The regions are `(O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z` for a lawful exact oracle `O` and a fresh supersink `z`. Pairwise disjointness is `PairwiseDisjoint id` on the family.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Theorem 3.2 and its proof (pp. 7-8, region sizes summed over the recursion levels); Section 1 (p. 3: 'Their active terminal labels are disjoint, so the region-size bounds add across a level'); trace example of Section 4.1 (p. 10).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem level_mass_total (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- one recursion level: pairwise disjoint groups of remaining labels
    (∀ F : Finset (Finset ℕ), (∀ J ∈ F, J ⊆ C) → (F : Set (Finset ℕ)).PairwiseDisjoint id →
      (∑ J ∈ F, ((mass (fun n => if n % 2 = 0 then 3 else 2)
          ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ)) ≤
        5 * (F.biUnion id).card) ∧
    -- a recursion tree: D levels, each a pairwise disjoint family of subgroups of one list J₀
    (∀ (J₀ : Finset ℕ) (D : ℕ) (lev : ℕ → Finset (Finset ℕ)), J₀ ⊆ C →
      (∀ i < D, ∀ J ∈ lev i, J ⊆ J₀) → (∀ i < D, (lev i : Set (Finset ℕ)).PairwiseDisjoint id) →
      (∑ i ∈ range D, ∑ J ∈ lev i, ((mass (fun n => if n % 2 = 0 then 3 else 2)
          ((O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z) : ℕ) : ℝ)) ≤
        5 * D * J₀.card) := by sorry

end ChenCapacityTerminals.Exact.Trace
