-- Prove2me | Theorems.hex_7e.hex_42.Thm_ErdosHajnal_prime_six_leaffree
-- name    : ErdosHajnal.prime_six_leaffree
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-05T00:31:39.573828+00:00
-- url     : https://prove2.me/theorems/7e4214a9-6b50-53ab-8a5f-dc66191327b9
-- title:
--   The six-vertex leaf-free case of the prime Erdős–Hajnal problem
-- statement:
--   **The six-vertex leaf-free case of the prime Erdős–Hajnal problem.**
--
--   Let $G$ be a finite simple graph on exactly six vertices that is **prime**: every module of $G$ is empty, all of $V(G)$, or a singleton. Suppose that neither $G$ nor its complement has a vertex of degree one. Then $G$ has the **Erdős–Hajnal property**: there is $c>0$ such that every finite $G$-free graph $X$ contains a clique or an independent set of size at least $|V(X)|^c$.
--
--   For a prime graph on at least three vertices the hypothesis is equivalent to $2\le\deg(v)\le 3$ for every vertex. Primeness excludes isolated vertices (if $v$ is isolated then $V(G)\setminus\{v\}$ is a nontrivial module) and universal vertices (apply the same to the complement), and a vertex of degree one in $G^{\mathsf c}$ is a vertex of degree $|V|-2=4$ in $G$. Up to isomorphism there are exactly six prime graphs on six vertices with no vertex of degree one in $G$ or in $G^{\mathsf c}$; they form three complementary pairs: the $6$-cycle and the triangular prism, the $5$-cycle with a vertex adjacent to two adjacent vertices and its complement, and two further complementary pairs, each consisting of a seven-edge and an eight-edge graph. All six have minimum degree two and maximum degree three.
--
--   This is the six-vertex analogue of the five-vertex case. The six-vertex graphs whose Erdős–Hajnal property is already known — the two graphs of Figure 2 of Nguyen–Scott–Seymour and the $E$-graph and Bird of Huang–Ju–Zhou — all have a vertex of degree one and are therefore excluded here; the parent theorem handles them by the leaf reduction. The present statement is the remaining finite case. Its content is the six listed graphs, but each is a genuine single-graph Erdős–Hajnal statement: even for the $6$-cycle the polynomial bound is open.
--
--   **Formalization Note** `ErdosHajnal.IsPrimeGraph G` is primeness, `ErdosHajnalConjectureFor G` is the Erdős–Hajnal property of the forbidden graph $G$, and `Gᶜ` is the complement. The hypotheses `hl` and `hlc` say that $G$ and $G^{\mathsf c}$ have no vertex of degree one.
-- source:
--   The statement is the six-vertex remainder after the substitution reduction of N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170, and the leaf reduction of T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the AMS (2026), arXiv:2307.06455, Theorem 1.7. The classification of the six graphs is an elementary enumeration of the $2^{15}$ labelled graphs on six vertices. The known six-vertex cases are T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the AMS (2026), arXiv:2307.06455, Figure 2, and S. Huang, Y. Ju, Y. Zhou, Erdős–Hajnal conjecture beyond five-vertex graphs, arXiv:2606.06258, Theorems 1.10 and 1.11.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem prime_six_leaffree {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : IsPrimeGraph G) (h6 : Fintype.card V = 6)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
