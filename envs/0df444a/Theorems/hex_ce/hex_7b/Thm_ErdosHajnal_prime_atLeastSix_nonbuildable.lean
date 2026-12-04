-- Prove2me | Theorems.hex_ce.hex_7b.Thm_ErdosHajnal_prime_atLeastSix_nonbuildable
-- name    : ErdosHajnal.prime_atLeastSix_nonbuildable
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-04T19:43:05.867312+00:00
-- url     : https://prove2.me/theorems/ce7b9fb2-2db5-5dde-bcfa-5fa26f2e0fca
-- title:
--   Erdős–Hajnal for prime graphs with at least six vertices outside the buildable family
-- statement:
--   **Erdős–Hajnal for prime graphs with at least six vertices outside the buildable family.**
--
--   Let $G$ be a finite simple graph with at least six vertices that is **prime**: every module of $G$ is empty, all of $V(G)$, or a singleton. Suppose moreover that $G$ and its complement are not both **buildable**, where buildable means that every prime induced subgraph on at least three vertices has a vertex of degree one. The theorem states that $G$ has the Erdős–Hajnal property: there is $c>0$ such that every finite $G$-free graph contains a clique or an independent set of size at least $|V(G)|^c$.
--
--   This is the remaining open core of the prime case of the Erdős–Hajnal conjecture after removing two known inputs. The first is the five-vertex case, now a theorem: the four prime graphs on five vertices are the bull, $C_5$, $P_5$ and $\overline{P_5}$, handled respectively by Chudnovsky–Safra, Chudnovsky–Scott–Seymour–Spirkl, and Nguyen–Scott–Seymour; together with the at-most-four-vertex case this gives the Erdős–Hajnal property for every graph on at most five vertices. The second is the infinite buildable family of Nguyen–Scott–Seymour, *Induced subgraph density. IV*. The present statement isolates the prime graphs with at least six vertices that do not fall under the buildable theorem. Only a few six-vertex cases are known beyond it: the $E$-graph and the Bird graph of Huang–Ju–Zhou, the six-vertex graph of Tran–Nguyen, and the leaf-reducible graphs of Nguyen–Scott–Seymour.
--
--   **Formalization Note** `ErdosHajnal.IsPrimeGraph G` is primeness, `ErdosHajnal.IsBuildable G` is the class $\mathcal J$ of the source, and `ErdosHajnalConjectureFor G` is the Erdős–Hajnal property of $G$. The hypothesis `¬ (IsBuildable G ∧ IsBuildable Gᶜ)` says that $G$ lies outside the known buildable family.
-- source:
--   N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170; T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the American Mathematical Society (2026), arXiv:2307.06455; T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. VII. The five-vertex path, Proceedings of the London Mathematical Society 132 (2026), e70133; M. Chudnovsky, S. Safra, The Erdős–Hajnal conjecture for bull-free graphs, Journal of Combinatorial Theory, Series B 98 (2008), 1301–1310; M. Chudnovsky, A. Scott, P. Seymour, S. Spirkl, Erdős–Hajnal for graphs with no 5-hole, Proceedings of the London Mathematical Society 126 (2023), 997–1014; S. Huang, Y. Ju, Y. Zhou, Erdős–Hajnal conjecture beyond five-vertex graphs, arXiv:2606.06258; V.-H. Tran, T. M. Nguyen, The Erdős–Hajnal property for a six-vertex graph, arXiv:2608.28551.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem prime_atLeastSix_nonbuildable {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : IsPrimeGraph G) (h6 : 6 ≤ Fintype.card V)
    (hb : ¬ (IsBuildable G ∧ IsBuildable Gᶜ)) :
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
