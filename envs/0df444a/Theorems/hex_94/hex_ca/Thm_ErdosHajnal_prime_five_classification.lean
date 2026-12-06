-- Prove2me | Theorems.hex_94.hex_ca.Thm_ErdosHajnal_prime_five_classification
-- name    : ErdosHajnal.prime_five_classification
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-04T21:26:55.093605+00:00
-- url     : https://prove2.me/theorems/94caa440-3dec-5f70-b36d-debc97fb1c2a
-- title:
--   Prime graphs on five vertices
-- statement:
--   **Prime graphs on five vertices.**
--
--   Let $H$ be a finite simple graph on exactly five vertices. A set $M \subseteq V(H)$ is a **module** if every vertex outside $M$ is adjacent to every vertex of $M$ or to none of them. The graph $H$ is **prime** if its only modules are $\emptyset$, $V(H)$, and the singletons. The theorem states that every prime graph on five vertices is isomorphic to one of four graphs: the five-vertex path $P_5$, the bull (a triangle with two pendant edges), the five-cycle $C_5$, or the house $\overline{P_5}$, the complement of $P_5$.
--
--   This is the finite structural classification behind the Erdős–Hajnal theorem for graphs on at most five vertices. The prime graphs on at most four vertices are $P_4$ and the two two-vertex graphs, and the only prime graphs on five vertices are the four listed here. The classification reduces the five-vertex case to the known cases of Chudnovsky–Safra (the bull), Chudnovsky–Scott–Seymour–Spirkl ($C_5$) and Nguyen–Scott–Seymour ($P_5$); the house follows from $P_5$ by taking complements, and the non-prime graphs from the substitution theorem of Alon–Pach–Solymosi.
--
--   **Formalization Note** `ErdosHajnal.IsPrimeGraph` is primeness for `Finset` modules, `pathGraph 5` is $P_5$, `bullGraph` is the bull, `cycleGraph 5` is $C_5$, and `(pathGraph 5)ᶜ` is the house. The conclusion uses `Nonempty (H ≃g ...)`, graph isomorphism in Mathlib.
-- source:
--   T. F. Bloom, Erdős Problem #61, https://www.erdosproblems.com/61, accessed 2026-12-04; N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170; M. Chudnovsky, S. Safra, The Erdős–Hajnal conjecture for bull-free graphs, Journal of Combinatorial Theory, Series B 98 (2008), 1301–1310; M. Chudnovsky, A. Scott, P. Seymour, S. Spirkl, Erdős–Hajnal for graphs with no 5-hole, Proceedings of the London Mathematical Society 126 (2023), 997–1014; T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. VII. The five-vertex path, Proceedings of the London Mathematical Society 132 (2026), e70133.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Basic
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem prime_five_classification {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 5) (hprime : IsPrimeGraph H) :
    Nonempty (H ≃g pathGraph 5) ∨ Nonempty (H ≃g bullGraph) ∨
      Nonempty (H ≃g cycleGraph 5) ∨ Nonempty (H ≃g (pathGraph 5)ᶜ) := by
  sorry

end ErdosHajnal
