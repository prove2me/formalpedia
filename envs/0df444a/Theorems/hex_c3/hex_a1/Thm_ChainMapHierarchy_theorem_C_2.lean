-- Prove2me | Theorems.hex_c3.hex_a1.Thm_ChainMapHierarchy_theorem_C_2
-- name    : ChainMapHierarchy.theorem_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:36.856499+00:00
-- url     : https://prove2.me/theorems/c3a18079-7c3c-58b8-b16c-b4ad26311b93
-- title:
--   Theorem C.2 — the cap product of a cycle and a cocycle is a cycle and descends to (co)homology
-- statement:
--   Let $C$ be a based binary chain complex with a cup product. For every $p$-cycle $b$ and every $q$-cocycle $a$, the cap product $b\frown a$ of Definition C.1 is a $(p-q)$-cycle. Its homology class depends only on the homology class of $b$ and the cohomology class of $a$. Hence $[b]\frown[a]=[b\frown a]$ is a well-defined product (Eq. (C2)).
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem C.2, p. 64

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem C.2** (Generalized Poincaré duality from the cap product), arXiv:2609.02999v1,
p. 64.

Let `C` be a based binary chain complex with a cup product. For every `p`-cycle `b` and
`q`-cocycle `a`, the cap product `b ⌢ a` (Definition C.1) is a `(p - q)`-cycle, and its homology
class only depends on the homology class of `b` and the cohomology class of `a`; hence
`[b] ⌢ [a] = [b ⌢ a]` is a well-defined product (Eq. (C2)). -/
theorem theorem_C_2 (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (p q : ℤ) :
    (∀ b ∈ C.cycles p, ∀ a ∈ C.cocycles q,
      capProd P.toCochainProduct p q b a ∈ C.cycles (p - q)) ∧
    (∀ b ∈ C.cycles p, ∀ b' ∈ C.cycles p, ∀ a ∈ C.cocycles q, ∀ a' ∈ C.cocycles q,
      b' - b ∈ C.boundaries p → a' - a ∈ C.coboundaries q →
        capProd P.toCochainProduct p q b' a' - capProd P.toCochainProduct p q b a ∈
          C.boundaries (p - q)) := by sorry

end ChainMapHierarchy
