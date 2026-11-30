-- Prove2me | Theorems.hex_5f.hex_f7.Thm_ChenCapacityTerminals_Exact_Trace_low_guess_batch_regions
-- name    : ChenCapacityTerminals.Exact.Trace.low_guess_batch_regions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:35.010137+00:00
-- url     : https://prove2.me/theorems/5ff7134d-be4d-5a51-9564-817b959e5334
-- title:
--   Trace example at the incorrect guess $U=16\le\lambda$: regions are unions of pairs inside $J$, and every leaf returns nothing
-- statement:
--   This runs the final batch of the Section 4.1 trace example of the source at an incorrect scale. The schedule of Section 4 tries every power of two $L$ with $U=2L$. Its proof of Theorem 1.1 notes that "All reported candidates, even at an incorrect guess, are original cuts". Lemma 3.1, claim 1, says that a terminal left outside the region has minimum-cut value at least $U$. Here the guess is $L=8$, so $U=16\le\lambda=17$ and nothing below $U$ can be reported.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root. Let $z\ge2P+2$ be a fresh supersink. Then at threshold $U=16$:
--   1. for every group $J\subseteq C$, the Lemma 3.1 oracle region is the union of the pairs lying wholly inside $J$:
--   $$
--   B(J)=\bigcup_{i\,:\,\{a_i,b_i\}\subseteq J}\{a_i,b_i\}=\{n\in C:\ \forall m\in C,\ \lfloor m/2\rfloor=\lfloor n/2\rfloor\Rightarrow m\in J\};
--   $$
--   2. consequently, every single-label leaf $J=\{n\}$ returns the empty region, so it certifies nothing below $U$.
--
--   Compare `ChenCapacityTerminals.Exact.Trace.final_batch_group_regions`: at the correct guess $L=16$ ($U=32$), the region is the union of the pairs that merely *meet* $J$, and every leaf reports $17$.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork R J 16 z`. $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 schedule ('try all integral powers of two L ... Put U = 2L') and proof of Theorem 1.1 ('All reported candidates, even at an incorrect guess, are original cuts'); Lemma 3.1 claim 1; trace example of Section 4.1 (p. 10).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem low_guess_batch_regions (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i (so both labels of pair i have n / 2 = i + 1)
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- at the guess L = 8, U = 2L = 16 ≤ λ = 17: the Lemma 3.1 region of a group J is the union of
    -- the pairs lying wholly inside J ...
    (∀ J ⊆ C, (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∀ m ∈ C, m / 2 = n / 2 → m ∈ J) ∧
    -- ... so every single-label leaf returns the empty region and reports no cut below U
    (∀ n ∈ C, (O ⟨enclosureNetwork R {n} 16 z, 0, z⟩).shore.erase z = ∅) := by sorry

end ChenCapacityTerminals.Exact.Trace
