-- Prove2me | Theorems.hex_c0.hex_12.Thm_RGC_two_lift_charpoly_of_signing
-- name    : RGC.two_lift_charpoly_of_signing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-07T17:41:35.027206+00:00
-- url     : https://prove2.me/theorems/c012025f-73b9-5dd8-b005-6deb027cb1eb
-- title:
--   Spectral split of a signed 2-lift for an edge signing: $\chi_{\mathrm{lift}} = \chi_{A(G)} \cdot \chi_{A_s}$
-- statement:
--   **Spectral split of a signed 2-lift.** Let $G$ be a finite simple graph and let $s$ be an edge signing of $G$, that is, $s(e)\in\{1,-1\}$ for every edge $e$. The characteristic polynomial of the 2-lift of $G$ associated with $s$ factors as
--
--   $$\chi_{\mathrm{lift}} \;=\; \chi_{A(G)} \cdot \chi_{A_s},$$
--
--   an identity in $\mathbb{Z}[X]$, where $A(G)$ is the adjacency matrix of $G$ and $A_s$ is the signed adjacency matrix.
--
--   Equivalently, the $2n$ eigenvalues of the lift are, with multiplicity, the $n$ old eigenvalues of $A(G)$ and the $n$ new eigenvalues of $A_s$. Compared with the earlier milestone `RGC.two_lift_charpoly`, the hypothesis that $s$ takes only the values $\pm1$ on edges is added: the lift treats every value other than $1$ as $-1$, while $A_s$ uses the value itself, so the identity fails for other values.
-- source:
--   Y. Bilu, N. Linial, "Lifts, discrepancy and nearly optimal spectral gap", Combinatorica 26 (2006), 495-519, https://doi.org/10.1007/s00493-006-0029-7. — the new eigenvalues of a signed 2-lift are exactly the eigenvalues of the signed adjacency matrix.

import Definitions.hex_46.hex_22.Def_RGC_Graphs
import Definitions.hex_c6.hex_30.Def_RGC_Signings
import Definitions.hex_d0.hex_a9.Def_RGC_Lifts
open scoped Classical

namespace RGC

/-- **Spectral decomposition of a signed 2-lift.** For an edge signing `s` of `G` (values
`1` or `-1` on every edge), the characteristic polynomial of the 2-lift of `G` associated
with `s` factors as the product of the characteristic polynomial of the adjacency matrix
of `G` (the old eigenvalues, coming from functions constant on fibres) and the
characteristic polynomial of the signed adjacency matrix (the new eigenvalues, coming from
antisymmetric functions). -/
theorem two_lift_charpoly_of_signing (α : Type) [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (s : Sym2 α → ℤ) (hs : IsEdgeSigning G s) :
    (twoLiftAdjMatrix G s).charpoly =
      (G.adjMatrix ℤ).charpoly * (signedAdjMatrix G s).charpoly := by
  sorry

end RGC
