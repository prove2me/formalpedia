-- Prove2me | Theorems.hex_cf.hex_65.Thm_ChainMapHierarchy_lemma_V_7
-- name    : ChainMapHierarchy.lemma_V_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:54.477362+00:00
-- url     : https://prove2.me/theorems/cf651112-fbd0-5765-85e2-55d61053d02d
-- title:
--   Lemma V.7 — integrated-Leibniz invariants give $\ell$-cycles of $C^{\otimes\ell}$
-- statement:
--   Let $\smile$ be a bilinear cochain product on a based binary chain complex $C$ that satisfies the $\ell$-fold integrated Leibniz rule of Eq. (243) with respect to an $\ell$-cycle $M$, where $\ell=n+1$. Then the invariant tensor $\hat I_M$ of Eq. (258) is an $\ell$-cycle of the $\ell$-fold tensor power $C_\bullet^{\otimes\ell}$, which is $\simeq[C^\bullet,[C^\bullet,[\cdots,C_\bullet]]]$ by Theorem III.20.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Lemma V.7, p. 53

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Lemma V.7** (Cohomology invariants in the chain map hierarchy), arXiv:2609.02999v1, p. 53.

Let `⌣` be a bilinear cochain product on a based binary chain complex `C` satisfying the `ℓ`-fold
integrated Leibniz rule (Eq. (243)) with respect to an `ℓ`-cycle `M`, `ℓ = n + 1`. Then the
invariant tensor `Î_M` of Eq. (258) is an `ℓ`-cycle of the `ℓ`-fold tensor power `C_•^{⊗ℓ}`
(`≃ [C^•, [C^•, [⋯, C_•]]]` by Theorem III.20). -/
theorem lemma_V_7 (C : F2Complex) (hC : C.IsChainComplex) (P : CochainProduct C) (n : ℕ)
    (M : C.ι → ZMod 2) (hM : M ∈ C.cycles ((n : ℤ) + 1)) (hIL : IntegratedLeibniz P n M) :
    invariantTensor P n M ∈ (tensorPow C n).cycles ((n : ℤ) + 1) := by sorry

end ChainMapHierarchy
