-- Prove2me | Theorems.hex_58.hex_b1.Thm_RGC_two_lift_charpoly
-- name    : RGC.two_lift_charpoly
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-06T11:57:53.059898+00:00
-- url     : https://prove2.me/theorems/58b12d8e-59eb-53a4-b0bf-872656ff1299
-- title:
--   Spectral split of a signed 2-lift: $\chi_{\mathrm{lift}} = \chi_{A(G)} \cdot \chi_{A_s}$
-- statement:
--   **Milestone 4.** The characteristic polynomial of the 2-lift of $G$ associated with a signing $s$ factors as the product of the characteristic polynomial of the adjacency matrix of $G$ and the characteristic polynomial of the signed adjacency matrix:
--
--   $$\chi_{\mathrm{twoLiftAdjMatrix}\ G\ s} \;=\; \chi_{A(G)} \cdot \chi_{A_s},$$
--
--   as an identity of polynomials in $\mathbb{Z}[X]$.
--
--   Equivalently, the $2n$ eigenvalues of the lift are, with multiplicity, the $n$ old eigenvalues of $A(G)$ (coming from functions constant on fibres) and the $n$ new eigenvalues of the signed matrix $A_s$ (coming from functions antisymmetric on fibres). This is the elementary linear algebra behind the Bilu--Linial process: one step of the random lift samples exactly the spectrum of $A_s$, so the goal conjecture is a statement about what the process can sample.
-- source:
--   Y. Bilu, N. Linial, "Lifts, discrepancy and nearly optimal spectral gap", Combinatorica 26 (2006), 495-519, https://doi.org/10.1007/s00493-006-0029-7. — the new eigenvalues of a signed 2-lift are exactly the eigenvalues of the signed adjacency matrix.

import Definitions.hex_46.hex_22.Def_RGC_Graphs
import Definitions.hex_c6.hex_30.Def_RGC_Signings
import Definitions.hex_d0.hex_a9.Def_RGC_Lifts
open scoped Classical

namespace RGC

/-- **Spectral decomposition of a signed 2-lift.** The characteristic polynomial of the
2-lift of `G` associated with a signing `s` factors as the product of the characteristic
polynomial of the adjacency matrix of `G` (the old eigenvalues, coming from functions
constant on fibres) and the characteristic polynomial of the signed adjacency matrix
(the new eigenvalues, coming from antisymmetric functions). This identifies the
eigenvalues sampled by one step of the Bilu--Linial random lift process. -/
theorem two_lift_charpoly (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (s : Sym2 α → ℤ) :
    (twoLiftAdjMatrix G s).charpoly =
      (G.adjMatrix ℤ).charpoly * (signedAdjMatrix G s).charpoly := by
  sorry

end RGC
