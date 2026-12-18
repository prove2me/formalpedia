-- Prove2me | Theorems.hex_93.hex_3c.Thm_IdentifyControl_RawEncoding_mkFPId_transport
-- name    : IdentifyControl.RawEncoding.mkFPId_transport
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:34.867186+00:00
-- url     : https://prove2.me/theorems/933c00e4-1c91-5592-8bf0-2e148b135920
-- title:
--   Identification with forbidden pairs transfers to the coded instance
-- statement:
--   Transport of identification with forbidden pairs from a typed digraph to the coded instance it is numbered by.
--
--   Let $G=(V,E)$ be a finite digraph with nodes $s\neq t$, a list $L$ of pairs of distinct arcs, and a flag function $\beta : E\to\{\mathrm{true},\mathrm{false}\}$ with $\bar E=\{e:\beta(e)\}$. Let the raw instance $r$ represent $(G,s,t,L,\beta)$ along an injective node numbering and a complete duplicate-free arc enumeration. For $k\in\mathbb N$, let $I=\mathrm{mkFPId}(r,k)$ be the coded instance $(D_I,s_I,t_I,\mathcal F_I,\bar E_I,k)$ of Theorem C.2. Write $\mathcal P_{\mathcal F}$ for the $s$-$t$-paths containing no forbidden pair. Then:
--
--   1. there is $S'$ with $|S'|\le k$ such that $S'\cup\bar E_I$ is identifying for $\{\mathbb 1_P : P\in\mathcal P_{\mathcal F_I}(D_I)\}$ if and only if there is $S\subseteq E$ with $|S|\le k$ such that
--   $$
--   S\cup\bar E \text{ is identifying for } \{\mathbb 1_P : P\in\mathcal P_{L}(G)\};
--   $$
--   2. if $G$ is acyclic, so is $D_I$;
--   3. if every arc of $G$ lies on a path of $\mathcal P_L(G)$, then every arc of $D_I$ lies on a path of $\mathcal P_{\mathcal F_I}(D_I)$;
--   4. if the second arc of every pair of $L$ lies in $\bar E$, then $F\cap\bar E_I\neq\emptyset$ for every $F\in\mathcal F_I$.
--
--   This transfers the typed correctness of the three-copies reduction of Theorem C.2 to the coded instances on which the complexity classes are defined.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.2 (pp. 22-24); the coded instance is mkFPId of the definition IdentifyControl_RawEncodingFP

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
import Definitions.hex_35.hex_f2.Def_IdentifyControl_RawEncodingFP

set_option autoImplicit false

open IdentifyControl

namespace IdentifyControl.RawEncoding

theorem mkFPId_transport {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Digraph V E) (s t : V) (L : List (E × E)) (Eb : E → Bool) (ι : V → ℕ) (enum : List E)
    (rf : RFP) (h : RepAt G s t L Eb ι enum rf) (hst : s ≠ t) (hL : ∀ p ∈ L, p.1 ≠ p.2) (k : ℕ) :
    ((∃ S : Finset (Fin (mkFPId rf k).G.arcs.length), S.card ≤ (mkFPId rf k).k ∧
        IsIdentifying ((mkFPId rf k).G.toDigraph.XvalidPath (mkFPId rf k).s (mkFPId rf k).t
          (mkFPId rf k).pairs) (S ∪ (mkFPId rf k).Ebar)) ↔
      (∃ S : Finset E, S.card ≤ k ∧
        IsIdentifying (G.XvalidPath s t (ThreeCopies.FpL L))
          (S ∪ Finset.univ.filter (fun e => Eb e = true)))) ∧
    (G.IsDAG → (mkFPId rf k).G.toDigraph.IsDAG) ∧
    ((∀ e, ∃ P, G.IsValidPath s t (ThreeCopies.FpL L) P ∧ e ∈ P) →
      ∀ e, ∃ P, (mkFPId rf k).G.toDigraph.IsValidPath (mkFPId rf k).s (mkFPId rf k).t
        (mkFPId rf k).pairs P ∧ e ∈ P) ∧
    ((∀ p ∈ L, Eb p.2 = true) →
      ∀ f ∈ (mkFPId rf k).pairs, (f ∩ (mkFPId rf k).Ebar).Nonempty) := by sorry

end IdentifyControl.RawEncoding
