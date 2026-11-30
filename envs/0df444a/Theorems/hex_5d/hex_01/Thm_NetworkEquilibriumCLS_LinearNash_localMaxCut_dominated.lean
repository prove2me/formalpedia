-- Prove2me | Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated
-- name    : NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:42:42.09006+00:00
-- url     : https://prove2.me/theorems/5d01dbd4-6188-5689-b474-fc8c3a89d600
-- title:
--   Dominance at a local optimum of Max-Cut
-- statement:
--   Let $b$ be a local optimum of a Max-Cut instance with symmetric edge weights $W$, let $q$ be a vertex, $S$ a set of vertices and $c\in\{0,1\}$ a side. Suppose the bias that $q$ experiences from $S$ toward side $c$ strictly exceeds the total weight of the remaining edges at $q$:
--
--   $$\sum_{r\in S,\ b_r = 1-c} W_{qr} \;-\; \sum_{r\in S,\ b_r = c} W_{qr} \;>\; \sum_{r\notin S} W_{qr}.$$
--
--   Then $b_q = c$.
--
--   This is the dominance principle used repeatedly in Appendix C of Fotakis et al.: when the bias from a set of neighbours outweighs everything else attached to a vertex, the vertex is forced to the side that set prefers, whatever its other neighbours do.
--
--   **Formalization Note** The inequality is stated additively, moving the subtracted term to the left, so that all quantities stay natural numbers.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games, arXiv:1911.08704v2, Appendix C.1, p.27 (Definition (Bias)) and its use throughout Appendix C (e.g. proof of Lemma 10, p.33-34)

import Mathlib
import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
open Finset

theorem NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut w b)
    (q : Fin n) (S : Finset (Fin n)) (c : Bool)
    (hdom : (∑ r ∈ S.filter (fun r => b r = c), NetworkEquilibriumCLS.LinearNash.symW w q r) +
        (∑ r ∈ Sᶜ, NetworkEquilibriumCLS.LinearNash.symW w q r) < ∑ r ∈ S.filter (fun r => b r = !c), NetworkEquilibriumCLS.LinearNash.symW w q r) :
    b q = c := by sorry
