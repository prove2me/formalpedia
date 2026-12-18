-- Prove2me | Theorems.hex_5e.hex_6c.Thm_IdentifyControl_RawEncoding_mkC_transport
-- name    : IdentifyControl.RawEncoding.mkC_transport
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:55:17.671399+00:00
-- url     : https://prove2.me/theorems/5e6c2675-f12a-524f-9da2-1c4201b6f9d2
-- title:
--   Identification transfers to the coded completion instance
-- statement:
--   Transport of the identification problem from a typed digraph to the coded completion instance it is numbered by.
--
--   Let $G = (V, E)$ be a finite digraph with nodes $s \neq t$, let $\bar E = \{e : \beta(e)\}$ for a flag function $\beta$, and let the raw instance $r$ represent $(G, s, t, \emptyset, \beta)$ along an injective node numbering and a complete duplicate-free arc enumeration. For every $k \in \mathbb N$, let $I = \mathrm{mkC}(r, k)$ be the coded instance of Theorem C.4. Then:
--
--   1. there is $S'$ with $|S'| \le k$ and $S' \cup \bar E_I$ identifying for the $s_I$-$t_I$-paths of $I$ if and only if there is $S \subseteq E$ with $|S| \le k$ and
--   $$
--   S \cup \bar E \text{ identifying for } \{\chi_P : P \text{ an } s\text{-}t\text{-path of } G\};
--   $$
--   2. if every arc of $\bar E$ lies on an $s$-$t$-path of $G$, then every arc of $\bar E_I$ lies on an $s_I$-$t_I$-path of $I$.
--
--   This is the last step of the hardness proof of Theorem C.4: the coded instance has the same answer, and satisfies the same restriction, as the typed instance it numbers.
--
--   **Formalization Note** The flags are a Boolean function `Eb`, and $\bar E$ is `Finset.univ.filter (fun e => Eb e = true)`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proofs of Theorems C.1 (pp. 21-22), C.2 (pp. 22-24) and C.4 (pp. 24-27); the constructions are those of the definitions IdentifyControl_PathInterdiction, IdentifyControl_ThreeCopies, IdentifyControl_Subdivide, IdentifyControl_SwitchGadget and IdentifyControl_RawEncoding

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_a3.hex_a8.Def_IdentifyControl_RawEncoding

set_option autoImplicit false

open IdentifyControl

namespace IdentifyControl.RawEncoding

theorem mkC_transport {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Digraph V E) (s t : V) (Eb : E → Bool) (ι : V → ℕ) (enum : List E) (rf : RFP)
    (h : RepAt G s t [] Eb ι enum rf) (hst : s ≠ t) (k : ℕ) :
    ((∃ S : Finset (Fin (mkC rf k).G.arcs.length), S.card ≤ (mkC rf k).k ∧
        IsIdentifying ((mkC rf k).G.toDigraph.Xpath (mkC rf k).s (mkC rf k).t) (S ∪ (mkC rf k).Ebar)) ↔
      (∃ S : Finset E, S.card ≤ k ∧
        IsIdentifying (G.Xpath s t) (S ∪ Finset.univ.filter (fun e => Eb e = true)))) ∧
    ((∀ x ∈ Finset.univ.filter (fun e => Eb e = true), ∃ P, G.IsPath s t P ∧ x ∈ P) →
      ∀ e ∈ (mkC rf k).Ebar, ∃ P, (mkC rf k).G.toDigraph.IsPath (mkC rf k).s (mkC rf k).t P ∧ e ∈ P) := by sorry

end IdentifyControl.RawEncoding
