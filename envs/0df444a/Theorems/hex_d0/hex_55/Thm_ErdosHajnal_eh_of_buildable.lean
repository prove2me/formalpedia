-- Prove2me | Theorems.hex_d0.hex_55.Thm_ErdosHajnal_eh_of_buildable
-- name    : ErdosHajnal.eh_of_buildable
-- status  : Open
-- author  : @nirsi_math
-- created : 2026-12-04T19:42:54.037845+00:00
-- url     : https://prove2.me/theorems/d055e649-be1c-55b6-8aa3-c410f77de656
-- title:
--   Erdős–Hajnal for graphs buildable together with their complement
-- statement:
--   **Erdős–Hajnal for graphs buildable together with their complement.**
--
--   Let $G$ be a finite simple graph. A graph is **buildable** when every prime induced subgraph on at least three vertices has a vertex of degree one. The theorem states that if $G$ and its complement $\overline G$ are both buildable, then $G$ has the Erdős–Hajnal property: there is $c>0$ such that every finite $G$-free graph contains a clique or an independent set of size at least $|V(G)|^c$.
--
--   This is the single-graph case of Theorem 1.10 of Nguyen, Scott and Seymour, *Induced subgraph density. IV. New graphs with the Erdős–Hajnal property*: if $H_1$ and $\overline{H_2}$ are buildable, then every graph that is both $H_1$-free and $H_2$-free has a clique or a stable set of size at least $|G|^c$; taking $H_1=H_2=G$ gives the statement. The graphs that are buildable together with their complement are precisely the class $\mathcal H$ of that paper (Lemma 7.6), and Theorems 1.3 and 1.4 show that every member of $\mathcal H$ has the Erdős–Hajnal property. The class contains the bull and infinitely many prime graphs of every order at least four, and it supplied the first prime graphs with more than five vertices known to satisfy the conjecture.
--
--   **Formalization Note** `ErdosHajnal.IsBuildable` is the class $\mathcal J$ of the source, and `ErdosHajnalConjectureFor G` is the Erdős–Hajnal property of the forbidden graph $G$. The statement is the specialization of the source's pair theorem to $H_1 = H_2 = G$.
-- source:
--   T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the American Mathematical Society (2026), arXiv:2307.06455, Theorem 1.3, Theorem 1.4, Theorem 1.10, Lemma 7.6.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem eh_of_buildable {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : IsBuildable G) (hc : IsBuildable Gᶜ) :
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
