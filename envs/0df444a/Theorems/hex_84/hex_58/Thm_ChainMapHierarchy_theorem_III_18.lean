-- Prove2me | Theorems.hex_84.hex_58.Thm_ChainMapHierarchy_theorem_III_18
-- name    : ChainMapHierarchy.theorem_III_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:51.938484+00:00
-- url     : https://prove2.me/theorems/8458f186-d81b-5438-844c-dbada47005ae
-- title:
--   Theorem III.18 — $[C^\bullet,D_\bullet]\simeq D_\bullet\otimes C_\bullet$
-- statement:
--   For based chain complexes $C,D$ over $\mathbb F_2$ there is an isomorphism of chain complexes between the chain map complex $[C^\bullet,D_\bullet]$ and the tensor product $D_\bullet\otimes C_\bullet$ of $D_\bullet$ with the dual of $C^\bullet$ (Eq. (57)).
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the dual complex of $C^\bullet$ → $C_\bullet$ itself (the dual of the dual basis); reason: over $\mathbb F_2$ with based complexes the double dual is canonically $C_\bullet$ (p. 20)
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.18, p. 20

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.18** (Chain map complex as a tensor product), arXiv:2609.02999v1, p. 20.

For based chain complexes `C`, `D` over `𝔽₂` there is an isomorphism of chain complexes between
the chain map complex `[C^•, D_•]` and the tensor product `D_• ⊗ C_•` of `D_•` with the dual of
`C^•` (Eq. (57)). -/
theorem theorem_III_18 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex) :
    Nonempty (ChainIso (chainMapComplex C D) (tensor D C)) := by sorry

end ChainMapHierarchy
