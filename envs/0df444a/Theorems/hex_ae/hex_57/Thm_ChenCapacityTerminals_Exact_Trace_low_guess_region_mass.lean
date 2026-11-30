-- Prove2me | Theorems.hex_ae.hex_57.Thm_ChenCapacityTerminals_Exact_Trace_low_guess_region_mass
-- name    : ChenCapacityTerminals.Exact.Trace.low_guess_region_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:37:07.754903+00:00
-- url     : https://prove2.me/theorems/ae577dd0-c8ec-5caa-a152-d061fc1eeea1
-- title:
--   Trace example at the incorrect guess $U=16$: every region has $2b(B)=5|J\cap B|\le2(U/\eta)|J\cap B|$
-- statement:
--   This checks the mass bound of Lemma 3.1 of the source at an incorrect scale of its Section 4.1 trace example. Lemma 3.1 bounds the region by $b(B)\le(U/\eta)|J\cap B|$. Section 4.1 notes that "The conditioning tests use the new masses and rate, so incorrect scales have the same budget." At the guess $L=8$, so $U=16<\lambda=17$, the regions are the unions of the pairs lying wholly inside $J$ (`ChenCapacityTerminals.Exact.Trace.low_guess_batch_regions`).
--
--   Let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $0$. Use the masses $b(a_i)=3$, $b(b_i)=2$, at which $R$ is conditioned at rate $\eta=17/5$. Then:
--   1. the remaining labels are exactly $C=\{2,3,\dots,2P+1\}$;
--   2. for every group $J\subseteq C$, the region $B$ returned by the Lemma 3.1 oracle call at $U=16$ satisfies
--   $$
--   2\,b(B)\ =\ 5\,|J\cap B|\qquad\text{and}\qquad b(B)\ \le\ \frac{16}{17/5}\,|J\cap B| .
--   $$
--
--   So at the incorrect guess each member of $J$ in the region carries exactly mass $5/2$, within the allowance $U/\eta=80/17$.
--
--   **Formalization Note.** The region is `(O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z` for a lawful exact oracle `O` and a fresh supersink `z`. The mass is the mission's `mass` with $b(n)=3$ for even and $2$ for odd labels, and item 2 states the identity in natural numbers.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Lemma 3.1, mass bound b(B) <= (U/eta)|J cap B| (p. 7); Section 4.1 (p. 9: 'incorrect scales have the same budget'); trace example of Section 4.1 (p. 10).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem low_guess_region_mass (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- the remaining labels are exactly 2, …, 2P + 1 ...
    (∀ n, n ∈ C ↔ 2 ≤ n ∧ n < 2 * P + 2) ∧
    -- ... and at the incorrect guess U = 16 every Lemma 3.1 region has mass exactly 5/2 per member
    -- of J ∩ B, within the budget (U / η) |J ∩ B| at the conditioning rate η = 17/5
    ∀ J ⊆ C,
      2 * mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z) =
          5 * (J ∩ (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z).card ∧
        ((mass (fun n => if n % 2 = 0 then 3 else 2) ((O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z) : ℕ) : ℝ) ≤
          16 / (17 / 5) * (J ∩ (O ⟨enclosureNetwork R J 16 z, 0, z⟩).shore.erase z).card := by sorry

end ChenCapacityTerminals.Exact.Trace
