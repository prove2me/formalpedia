-- Prove2me | Theorems.hex_ae.hex_87.Thm_ChainMapHierarchy_theorem_III_20
-- name    : ChainMapHierarchy.theorem_III_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:30:59.838498+00:00
-- url     : https://prove2.me/theorems/ae87c6da-5e87-5110-98cc-0d0f0681906e
-- title:
--   Theorem III.20 — the iterated chain map complex is a sparse based complex isomorphic to $\bigotimes_jC_{(i_j)}$
-- statement:
--   For every $\ell=n+1\ge1$ and every tuple $(C_{(i_1)},\dots,C_{(i_\ell)})$ of based chain complexes over $\mathbb F_2$, the iterated chain map complex $[C[\ell]]=[C_{(i_\ell)}^\bullet,[\cdots[C_{(i_2)}^\bullet,C_{(i_1)\bullet}]]]$, with its product basis, is a based chain complex. If every constituent has at most $w$ nonzero entries in every row and column of its boundary matrix, then $[C[\ell]]$ has at most $\ell w$: it is sparse for fixed $\ell$, and hence a qLDPC CSS code by Theorem III.2. Finally, $[C[\ell]]\simeq C_{(i_1)}\otimes\cdots\otimes C_{(i_\ell)}$ as chain complexes (Eq. (67)).
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: "sparse (with $\ell$ fixed)" (O(1), understood along families, p. 10) → row and column weights $\le\ell w$ when every constituent has $\le w$; reason: induction with Corollary III.16; the bound implies the family statement for fixed $\ell$
--   - encoding: chain/cochain orientations "inherited from the chosen iterated chain map complex" → the $C^{\ell-1}Z$-type orientation $[C_{(i_\ell)}^\bullet,[\cdots,C_{(i_1)\bullet}]]$ for an arbitrary tuple; reason: every other orientation is the same statement applied to the tuple with some $C_{(i_j)}$ replaced by their duals (Eq. (63)); the double dual is the complex itself
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.20, p. 23

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.20** (Iterated chain map complex as a qLDPC tensor product code),
arXiv:2609.02999v1, p. 23.

For every `ℓ = n + 1` and every tuple `(C_(i1), …, C_(iℓ))` of based chain complexes over `𝔽₂`, the
iterated chain map complex `[C[ℓ]] = [C_(iℓ)^•, [⋯ [C_(i2)^•, C_(i1)•]]]` with its product basis is
a based chain complex; if every constituent has at most `w` nonzero entries in every row and column
of its boundary matrix, `[C[ℓ]]` has at most `ℓ w` (sparse for fixed `ℓ`, hence a qLDPC CSS code by
Theorem III.2); and `[C[ℓ]]` is isomorphic as a chain complex to the repeated tensor product
`C_(i1) ⊗ ⋯ ⊗ C_(iℓ)` (Eq. (67)). -/
theorem theorem_III_20 (n : ℕ) (C : Fin (n + 1) → F2Complex) (hC : ∀ j, (C j).IsChainComplex) :
    (iterHom n C).IsChainComplex ∧
    (∀ w : ℕ, (∀ j, (C j).IsSparse w) → (iterHom n C).IsSparse ((n + 1) * w)) ∧
    Nonempty (ChainIso (iterHom n C) (iterTensor n C)) := by sorry

end ChainMapHierarchy
