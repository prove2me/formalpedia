-- Prove2me | Theorems.hex_80.hex_88.Thm_ChenCapacityTerminals_Exact_Trace_missed_sets_expand
-- name    : ChenCapacityTerminals.Exact.Trace.missed_sets_expand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:46:31.643614+00:00
-- url     : https://prove2.me/theorems/8088b0d5-4097-463c-8c06-3dd40f73e18f
-- title:
--   Trace example: every set missed by the terminal $h$ has $f(X)\ge\frac{17}{2}|X|\ge\frac{L}{2}|X|$ and $f(X)\ge\frac{17}{5}b(X)$
-- statement:
--   This instantiates, on the Section 4.1 trace example of the source, inequality (1) of the introduction, "A property of every missed cut". For $0<L\le\lambda$ the source constructs a terminal set $P_d$ "such that every such $X$ disjoint from $P_d$ satisfies $f(X)\ge\frac{L}{O(d^2\log n)}|X|$." It also notes: "It holds for all missed sets." In the trace example, "In the reference computation at $L=16$, parameter $d_0=17$, the only initial terminal is $h$."
--
--   Let $G$ be the trace network with $P\ge1$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Let $X$ be any set of vertices missed by the terminal set $\{h\}$ and avoiding the root, i.e. $X\subseteq V\setminus\{r,h\}$. Let $f(X)$ be the capacity entering $X$ in the original graph $G$. Then:
--   1. $f(X)\ge\tfrac{17}{2}|X|$;
--   2. $f(X)\ge\tfrac{17}{5}\,b(X)$ for the masses $b(a_i)=3$, $b(b_i)=2$;
--   3. in particular $f(X)\ge\frac{L}{2}|X|$ at the reference scale $L=16$.
--
--   So on this example the missed-cut inequality holds with the explicit constant $2$ in place of $O(d^2\log n)$.
--
--   **Formalization Note.** The proof transfers the conditioning rates of the pinned graph (`ChenCapacityTerminals.Exact.Trace.pinned_conditioning_rate`) back to $G$, using that restriction to $V\setminus\{r,h\}$ preserves cuts of such sets (`ChenCapacityTerminals.Exact.redirect_restriction`). The cut is the mission's `cut G X` and the mass is `mass`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1, 'A property of every missed cut', inequality (1) (p. 2); Theorem 2.1 (p. 4); trace example of Section 4.1 (p. 10: 'at L = 16, parameter d0 = 17, the only initial terminal is h').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem missed_sets_expand (P : ℕ) (hP : 0 < P) :
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- every set of vertices missed by the initial terminal set {h} (and avoiding the root r = 0)
    -- pays for its size and for its indegree mass in the ORIGINAL graph ...
    ∀ X ⊆ G.vertices, (0 : ℕ) ∉ X → (1 : ℕ) ∉ X →
      (17 / 2 : ℝ) * X.card ≤ cut G X ∧
      (17 / 5 : ℝ) * (mass (fun n => if n % 2 = 0 then 3 else 2) X : ℝ) ≤ cut G X ∧
      -- ... in particular f(X) ≥ (L/2) |X| at the reference scale L = 16
      (16 / 2 : ℝ) * X.card ≤ cut G X := by sorry

end ChenCapacityTerminals.Exact.Trace
