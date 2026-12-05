-- Prove2me | Theorems.hex_9f.hex_1a.Thm_ErdosHajnal_prime_atLeastSeven_leaffree
-- name    : ErdosHajnal.prime_atLeastSeven_leaffree
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-05T00:31:44.993474+00:00
-- url     : https://prove2.me/theorems/9f1a663f-27cd-577b-a4b7-88ee59ca26fe
-- title:
--   The leaf-free core of the prime Erdős–Hajnal problem for at least seven vertices
-- statement:
--   **The leaf-free core of the prime Erdős–Hajnal problem for at least seven vertices.**
--
--   Let $G$ be a prime graph on at least seven vertices, and suppose that neither $G$ nor its complement has a vertex of degree one. Then $G$ has the Erdős–Hajnal property: there is $c>0$ such that every finite $G$-free graph contains a clique or an independent set of size at least $|V(G)|^c$.
--
--   This is the infinite remaining case of the prime Erdős–Hajnal conjecture after the leaf reduction and the finite six-vertex case. A minimal counterexample to the prime case has no degree-one vertex in the graph or in its complement: otherwise the leaf reduction (Corollary 1.8 of Nguyen–Scott–Seymour, arXiv:2606.06258, the Erdős–Hajnal form of Theorem 1.7 of Nguyen–Scott–Seymour, arXiv:2307.06455) together with the substitution theorem reduces to a smaller graph. Since the six-vertex leaf-free case is a separate finite statement, the open core is exactly the present statement.
--
--   For a prime graph on at least three vertices the hypothesis is equivalent to $2\le\deg(v)\le|V|-3$ for every vertex: primeness excludes isolated and universal vertices, and a vertex of degree one in the complement is a vertex of degree $|V|-2$. In the leaf-free case the buildability hypothesis of the parent theorem is automatic, since a prime graph on at least three vertices with no vertex of degree one is itself a prime induced subgraph witnessing that it is not buildable. The statement is therefore precisely the part of the prime case not reached by the leaf reduction.
--
--   **Formalization Note** `ErdosHajnal.IsPrimeGraph G` is primeness, `ErdosHajnalConjectureFor G` is the Erdős–Hajnal property of the forbidden graph $G$, and `Gᶜ` is the complement. The hypotheses `hl` and `hlc` say that $G$ and $G^{\mathsf c}$ have no vertex of degree one.
-- source:
--   T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the AMS (2026), arXiv:2307.06455, Theorem 1.7; T. Nguyen, A. Scott, P. Seymour, Erdős–Hajnal conjecture beyond five-vertex graphs, arXiv:2606.06258, Corollary 1.8. The statement isolates the open core after these reductions and the finite six-vertex case.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem prime_atLeastSeven_leaffree {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : IsPrimeGraph G) (h7 : 7 ≤ Fintype.card V)
    (hl : ¬ ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (hlc : ¬ ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w) :
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
