-- Prove2me | Theorems.hex_92.hex_78.Thm_AgnosticTNS_Aux_C610_corollary_6_10
-- name    : AgnosticTNS.Aux.C610.corollary_6_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:43:07.040408+00:00
-- url     : https://prove2.me/theorems/9278e5d0-4b2e-55ee-afe9-c8968b9e02c4
-- title:
--   Rerouting preserves TNS classes: $S_d(G,\chi)\subseteq S_d(G',\chi^2)$ (Corollary 6.10)
-- statement:
--   This is Corollary 6.10 of Caro–McHugh–Strelchuk: a single entanglement-rerouting step gives an inclusion of tensor-network state classes.
--
--   Let $G=([n],E)$ be a graph, let $w:E\to\mathbb N$ be an assignment of bond dimensions, extended by $w(f)=1$ for pairs $f\notin E$, let $e=\{x,y\}\in E$ and let $z\in[n]\setminus\{x,y\}$. Let $(G',w')$ be obtained by rerouting $e$ through $z$ as in Theorem 6.8, that is, $E'=(E\setminus\{\{x,y\}\})\cup\{\{x,z\},\{y,z\}\}$, $w'(\{x,z\})=w(e)\,w(\{x,z\})$, $w'(\{y,z\})=w(e)\,w(\{y,z\})$ and $w'(f)=w(f)$ otherwise. Then:
--
--   1. For every weight function $w$,
--   $$
--   S_d(G,w)\subseteq S_d(G',w'). \qquad (6.12)
--   $$
--   2. If $1\le w(f)\le\chi$ for every $f\in E$, then every new edge weight satisfies $1\le w'(f)\le\chi^2$.
--   3. Consequently, for every $\chi$,
--   $$
--   S_d(G,\chi)\subseteq S_d(G',\chi^2). \qquad (6.13)
--   $$
--
--   Iterating this inclusion along a finite sequence of rerouting steps is what turns an arbitrary tensor network into an MPS (Theorem 6.11) or a TTN (Theorem 6.14) representation.
--
--   **Formalization Note** The proof imports the platform theorem `AgnosticTNS.Supplement.theorem_6_8` for (6.12). Part 2 uses that every extended weight lies in $[1,\chi]$; $\chi\ge1$ follows from the edge $\{x,y\}\in E$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 6.10, Eqs. (6.12)-(6.13), p.51-52

import Mathlib
import Theorems.hex_87.hex_80.Thm_AgnosticTNS_Supplement_theorem_6_8
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C610

theorem corollary_6_10 (n d : ℕ) (G : SimpleGraph (Fin n)) (x y z : Fin n) (hxy : G.Adj x y)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    (∀ w : G.edgeSet → ℕ, TNS d G w ⊆ TNS d (rerouteGraph G x y z) (rerouteWeight G w x y z)) ∧
    (∀ (χ : ℕ) (w : G.edgeSet → ℕ), (∀ e, 1 ≤ w e ∧ w e ≤ χ) →
      ∀ f, 1 ≤ rerouteWeight G w x y z f ∧ rerouteWeight G w x y z f ≤ χ ^ 2) ∧
    (∀ χ : ℕ, TNSchi d G χ ⊆ TNSchi d (rerouteGraph G x y z) (χ ^ 2)) := by sorry

end AgnosticTNS.Aux.C610
