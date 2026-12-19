-- Prove2me | Theorems.hex_67.hex_14.Thm_HochbaumShmoys_Uniform_all_pack_reach_polytime
-- name    : HochbaumShmoys.Uniform.all_pack_reach_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:28:09.255839+00:00
-- url     : https://prove2.me/theorems/67142473-fb54-5f77-9bea-d5510449966d
-- title:
--   all-pack path search is polynomial-time ($\delta=1/N$ fixed)
-- statement:
--   Deciding whether the layered graph of the procedure **all-pack** has an initial–success path takes polynomial time, for every fixed accuracy parameter $\delta=1/N$.
--
--   Fix an integer $N\ge 2$. A *normalized* bin-packing instance consists of:
--
--   1. bin sizes $1=\beta_0\ge\beta_1\ge\dots\ge\beta_{m-1}>0$, listed in the order in which all-pack packs them;
--   2. piece sizes $\pi_1,\dots,\pi_n\in(0,1]$.
--
--   All sizes are rational numbers. Hochbaum and Shmoys build from such an instance a multilayered directed graph $G_N(\beta,\pi)$. Its nodes are state vectors $(L;M;V_1,V_2,V)$ in the layers before and after each bin, together with a node *success*. Its arcs are the configuration arcs (conditions (1)–(3) of p. 545) and the update arcs (the function `update` of p. 546).
--
--   The theorem asserts that there is a function $R$ which, given $(\beta,\pi)$ encoded as two lists of binary rationals, is computable by a multitape Turing machine in time polynomial in the length of the encoding and satisfies
--   $$
--   R(\beta,\pi)=\mathsf{true}\iff \text{success is reachable from the initial node in } G_N(\beta,\pi).
--   $$
--
--   This is the polynomial-time part of all-pack: the graph has polynomially many nodes and arcs (Lemma 1, Lemma 2 and Corollary 2 of the source), so the existence of a path can be found by a layer-by-layer search. Combined with Lemma 3 (a truly feasible packing yields a path) and Lemma 4 (a path yields a $(2\delta+\delta^2)$-relaxed packing), it gives a polynomial-time relaxed decision procedure. That procedure underlies the dual-approximation PTAS for scheduling on uniform machines, which the weighted maximin share algorithm uses to estimate $\mathrm{WMMS}_i$.
--
--   **Formalization Note** The graph is the platform definition `HochbaumShmoys.Uniform.Arc` with nodes `Node`, evaluated at the real casts of the rational sizes. Reachability is `Relation.ReflTransGen` from `initialNode` to `Node.success`. The encoding is `encPair (encList Encoding.encRat) (encList Encoding.encRat)`, and polynomial time is Complexitylib's `ComputableInPolyTime`.
-- source:
--   D. S. Hochbaum and D. B. Shmoys, A polynomial approximation scheme for scheduling on uniform processors: using the dual approximation approach, SIAM J. Comput. 17(3) (1988) 539-551, Section 3, pp. 544-548: construction of the multilayered graph (conditions (1)-(3), p. 545; function update, p. 546), Lemma 1 and Lemma 2 / Corollary 2 (polynomial node and arc counts), and the statement that all-pack runs in polynomial time for fixed delta.

import Mathlib
import Definitions.hex_ce.hex_36.Def_HochbaumShmoys_Uniform_LayeredGraph
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair

open Turing.MultiTapeTM

namespace HochbaumShmoys.Uniform

theorem all_pack_reach_polytime (N : ℕ) (hN : 2 ≤ N) :
    ∃ R : List ℚ × List ℚ → Bool,
      ComputableInPolyTime R (encPair (encList Encoding.encRat) (encList Encoding.encRat)) encBool ∧
      ∀ (β π : List ℚ) (hm : 0 < β.length),
        (∀ t t' : Fin β.length, t ≤ t' → β[t'] ≤ β[t]) → β[0]'hm = 1 →
        (∀ t : Fin β.length, 0 < β[t]) → (∀ j : Fin π.length, 0 < π[j] ∧ π[j] ≤ 1) →
        (R (β, π) = true ↔ Relation.ReflTransGen
          (Arc N (fun t : Fin β.length => ((β[t] : ℚ) : ℝ))
            (fun j : Fin π.length => ((π[j] : ℚ) : ℝ)))
          (initialNode N (fun j : Fin π.length => ((π[j] : ℚ) : ℝ)) hm) Node.success) := by sorry

end HochbaumShmoys.Uniform
