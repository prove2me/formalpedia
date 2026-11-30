-- Prove2me | Theorems.hex_cb.hex_7e.Thm_ChenCapacityTerminals_Exact_Trace_first_batch_reports_nothing
-- name    : ChenCapacityTerminals.Exact.Trace.first_batch_reports_nothing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:05:37.655345+00:00
-- url     : https://prove2.me/theorems/cb7e3f65-4aa7-5ea2-990f-c2ada4078474
-- title:
--   Trace example, first batch: the oracle region for $J=\{h\}$ at $U=32$ is empty; $d_0=\lceil\sqrt{258}\rceil=17$
-- statement:
--   This is the first batch of the Section 4.1 trace example of the source: "In the reference computation at $L=16$, parameter $d_0=17$, the only initial terminal is $h$. Its pair cut has value 343 ... The initial incumbent stays at 118."
--
--   Let $O$ be a lawful exact oracle. Let $G$ be the trace network with $P\ge1$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$. Let $z\ge2P+2$ be a fresh supersink. Then:
--   1. the single oracle call of Lemma 3.1 for the batch $J=\{h\}$ at threshold $U=2L=32$ (arc $h\to z$ of capacity $32$) returns the empty region once $z$ is removed;
--   2. $G$ has $n=2P+2$ vertices;
--   3. for $P=128$, i.e. $n=258$, the initial parameter is $d_0=\lceil\sqrt{258}\rceil=17$;
--   4. the guess $L=16$ is good for $\lambda=17$:
--   $$
--   L\le\lambda<2L .
--   $$
--
--   Item 1 holds because every side containing $h$ costs at least $87+2P>32$, and every nonempty rooted side costs at least $\lambda=17>0$. So no region has negative objective $f(X)-32\,|J\cap X|$. Hence the first batch reports no cut below the threshold, and the incumbent from the singleton $\{a_1\}$ (value 118) is unchanged.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork G {1} 32 z`, and $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'In the reference computation at L = 16, parameter d0 = 17, the only initial terminal is h. Its pair cut has value 343 ... The initial incumbent stays at 118'; Lemma 3.1.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem first_batch_reports_nothing (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ) (hP : 0 < P)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- the first batch J = {h} at threshold U = 2L = 32: the Lemma 3.1 oracle call returns
    -- the empty region, so the batch reports no cut below U and the incumbent is unchanged
    (O ⟨enclosureNetwork G {1} 32 z, 0, z⟩).shore.erase z = ∅ ∧
    -- the reference parameters for P = 128: n = 258 vertices, d₀ = ⌈√n⌉ = 17, and the guess
    -- L = 16 is good for λ = 17 (L ≤ λ < 2L)
    (univ.image e).card = 2 * P + 2 ∧ ⌈Real.sqrt (2 * 128 + 2)⌉₊ = 17 ∧
    ((16 : ℝ) ≤ 17 ∧ (17 : ℝ) < 2 * 16) := by sorry

end ChenCapacityTerminals.Exact.Trace
