-- Prove2me | Theorems.hex_b8.hex_cb.Thm_IdentifyControl_RawEncoding_mkFP_transport
-- name    : IdentifyControl.RawEncoding.mkFP_transport
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:47.539881+00:00
-- url     : https://prove2.me/theorems/b8cb35d0-eb79-5172-b80f-76e3d28f4a4d
-- title:
--   Path interdiction transfers to the coded forbidden-pairs instance
-- statement:
--   Transport of Forbidden Pairs Path Interdiction from a typed digraph to the coded instance it is numbered by.
--
--   Let $G = (V, E)$ be a finite digraph with nodes $s \neq t$ and a list $L$ of pairs of distinct arcs, and let the raw instance $r$ represent $(G, s, t, L, \beta)$ along an injective node numbering and a complete duplicate-free arc enumeration (for some flag function $\beta$). For $k \in \mathbb N$, let $I = \mathrm{mkFP}(r, k)$ be the coded instance $(D_I, s_I, t_I, \mathcal F_I, k)$ of Theorem C.1. Then:
--
--   1. there is a set $S'$ of at most $k$ arcs of $D_I$ meeting every $s_I$-$t_I$-path of $D_I$ that contains no forbidden pair of $\mathcal F_I$ if and only if there is $S \subseteq E$ with $|S| \le k$ meeting every $s$-$t$-path of $G$ that contains no pair of $L$;
--   2. if $G$ is acyclic, so is $D_I$;
--   3. if every arc of $G$ lies on an $s$-$t$-path of $G$ avoiding the pairs of $L$, then every arc of $D_I$ lies on an $s_I$-$t_I$-path of $D_I$ avoiding the pairs of $\mathcal F_I$.
--
--   This transfers the typed correctness of the reductions of Theorems C.1 and C.2 to the coded instances on which the complexity classes are defined.
--
--   **Formalization Note** The pair-respecting paths of $G$ are `IsValidPath` with the pair family `ThreeCopies.FpL L` built from the list $L$. The same statement serves the instances `mkFPId` of Theorem C.2, which share graph, terminals and pairs with `mkFP`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proofs of Theorems C.1 (pp. 21-22) and C.2 (pp. 22-24); the constructions are those of the definitions IdentifyControl_PathInterdiction, IdentifyControl_ThreeCopies, IdentifyControl_RawEncoding and IdentifyControl_RawEncodingFP

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
import Definitions.hex_35.hex_f2.Def_IdentifyControl_RawEncodingFP

set_option autoImplicit false

open IdentifyControl

namespace IdentifyControl.RawEncoding

theorem mkFP_transport {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Digraph V E) (s t : V) (L : List (E × E)) (Eb : E → Bool) (ι : V → ℕ) (enum : List E)
    (rf : RFP) (h : RepAt G s t L Eb ι enum rf) (hst : s ≠ t) (hL : ∀ p ∈ L, p.1 ≠ p.2) (k : ℕ) :
    ((∃ S : Finset (Fin (mkFP rf k).G.arcs.length), S.card ≤ (mkFP rf k).k ∧
        ∀ P, (mkFP rf k).G.toDigraph.IsValidPath (mkFP rf k).s (mkFP rf k).t (mkFP rf k).pairs P →
          (S ∩ P).Nonempty) ↔
      (∃ S : Finset E, S.card ≤ k ∧
        ∀ P, G.IsValidPath s t (ThreeCopies.FpL L) P → (S ∩ P).Nonempty)) ∧
    (G.IsDAG → (mkFP rf k).G.toDigraph.IsDAG) ∧
    ((∀ e, ∃ P, G.IsValidPath s t (ThreeCopies.FpL L) P ∧ e ∈ P) →
      ∀ e, ∃ P, (mkFP rf k).G.toDigraph.IsValidPath (mkFP rf k).s (mkFP rf k).t (mkFP rf k).pairs P ∧
        e ∈ P) := by sorry

end IdentifyControl.RawEncoding
