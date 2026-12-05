-- Prove2me | Theorems.hex_78.hex_5c.Thm_ErdosHajnal_eh_of_viral
-- name    : ErdosHajnal.eh_of_viral
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-05T00:58:35.733093+00:00
-- url     : https://prove2.me/theorems/785c5d6d-a926-5c3f-8c5f-6d45b76dc317
-- title:
--   Viral graphs have the Erdős–Hajnal property
-- statement:
--   **Viral graphs have the Erdős–Hajnal property.**
--
--   Let $H$ be a finite graph. If $H$ is viral in the sense of `ErdosHajnal.Viral`, then $H$ has the Erdős–Hajnal property: there is $c>0$ such that every finite $H$-free graph $X$ contains a clique or an independent set of size at least $|V(X)|^c$.
--
--   This is the elementary direction of the equivalence of Bucić–Fox–Pham, *Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures* (arXiv:2403.08303), Theorem 4. The proof gives an explicit constant. Suppose $H$ is viral with exponent $d\ge 1$. Let $X$ be an $H$-free graph on $n$ vertices, so the counting hypothesis is vacuous. For $\varepsilon=n^{-1/(2d)}$ virality gives an $\varepsilon$-restricted set $S$ with $|S|\ge n^{1/2}$. If $G[S]$ has maximum degree at most $\varepsilon|S|$, a maximum independent set is maximal, so every vertex outside it has a neighbour in it and the union of its neighbourhoods covers the remaining vertices; hence an independent set of size at least $|S|/(\varepsilon|S|+1)\ge 1/(2\varepsilon)=n^{1/(2d)}/2$ exists; if instead the complement has maximum degree at most $\varepsilon|S|$, the same argument gives a clique. Taking $c=1/(4d)$ and handling graphs with at most $16^d$ vertices by a two-vertex homogeneous set proves the claim.
--
--   The hard direction, the Erdős–Hajnal property implies virality, is `ErdosHajnal.eh_to_viral`.
--
--   **Formalization Note** The statement is `Viral H → ErdosHajnalConjectureFor H`, with both properties defined in the imported platform modules.
-- source:
--   M. Bucić, J. Fox, H. T. Pham, Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures, arXiv:2403.08303, Theorem 4 (elementary direction); T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, arXiv:2307.06455, p. 5.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem eh_of_viral {W : Type} [Finite W] (H : SimpleGraph W) :
    Viral H → ErdosHajnalConjectureFor H := by
  sorry

end ErdosHajnal
