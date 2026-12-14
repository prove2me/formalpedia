-- Prove2me | Theorems.hex_c2.hex_cd.Thm_ChainMapHierarchy_lemma_V_5
-- name    : ChainMapHierarchy.lemma_V_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:04.676486+00:00
-- url     : https://prove2.me/theorems/c2cd4167-84b4-5a27-8ad7-47d902dd19f4
-- title:
--   Lemma V.5 — a $0$-cycle $\Delta$ of $[C^\bullet\otimes C^\bullet,C^\bullet]$ defines a cup product; sparsity transfers
-- statement:
--   Let $C$ be a based binary chain complex and $\Delta$ a $0$-cycle of $[C^\bullet\otimes C^\bullet,C^\bullet]$. Then $a\smile_\Delta b=\Delta_{p+q}(a\otimes b)$ (Eq. (251)) is a cup product. Write $\Delta_{p,q}:C^p\otimes C^q\to C^{p+q}$ for its components (Eq. (252)).
--   * If $\Delta_{p,q}$, as a matrix, has at most $w$ nonzero entries in every row and column, then $\smile_\Delta$ is output sparse in degrees $p,q$ with bound $w$.
--   * If the three-index tensor $(\Delta_{p,q})^{\alpha\beta}_\gamma$ has at most $w$ nonzero rows for each fixed $\alpha$ (indices $\beta$ with $(\Delta_{p,q})^{\alpha\beta}_\bullet\ne0$) and at most $w$ nonzero rows for each fixed $\beta$ (indices $\alpha$ with $(\Delta_{p,q})^{\alpha\beta}_\bullet\ne0$), then $\smile_\Delta$ is input sparse in degrees $p,q$ with bound $w$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: "O(1) number of non-zero rows for fixed $\alpha$ and O(1) number of non-zero rows for fixed $\beta$" → for fixed $\alpha$ at most $w$ indices $\beta$ whose row $(\Delta_{p,q})^{\alpha\beta}_\bullet$ is nonzero, and for fixed $\beta$ at most $w$ indices $\alpha$ whose row $(\Delta_{p,q})^{\alpha\beta}_\bullet$ is nonzero; reason: for fixed $\alpha$ the tensor is a matrix whose rows are indexed by $\beta$; this is exactly what input sparsity counts (reading the rows as $\gamma$-indices would make the clause false)
--   - reading: "sparse ⇒ input/output sparse" (O(1), understood along families, p. 10) → explicit bound $w$ in hypothesis and conclusion; reason: the family statement follows
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Lemma V.5, p. 52

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Lemma V.5** (Cup products from the chain map hierarchy), arXiv:2609.02999v1, p. 52.

Let `C` be a based binary chain complex and `Δ` a `0`-cycle of `[C^• ⊗ C^•, C^•]`. Then
`a ⌣_Δ b = Δ_{p+q}(a ⊗ b)` (Eq. (251)) is a cup product. Moreover, writing `Δ_{p,q}` for its
component `C^p ⊗ C^q → C^{p+q}` (Eq. (252)): if `Δ_{p,q}` has at most `w` nonzero entries in every
row and column as a matrix, `⌣_Δ` is output sparse in degrees `p, q` with bound `w`; and if, as a
three-index tensor `(Δ_{p,q})^{αβ}_γ`, it has at most `w` nonzero rows for each fixed `α` (indices
`β` with `(Δ_{p,q})^{αβ}_• ≠ 0`) and at most `w` nonzero rows for each fixed `β` (indices `α` with
`(Δ_{p,q})^{αβ}_• ≠ 0`), `⌣_Δ` is input sparse in degrees `p, q` with bound `w`. -/
theorem lemma_V_5 (C : F2Complex) (hC : C.IsChainComplex)
    (Δ : (ihom (tensor C.dual C.dual) C.dual).ι → ZMod 2)
    (hΔ : Δ ∈ (ihom (tensor C.dual C.dual) C.dual).cycles 0) :
    ∃ P : CupProduct C, (∀ a b, P.mul a b = cupDelta C Δ a b) ∧
      (∀ (p q : ℤ) (w : ℕ),
        (∀ γ : C.ι, C.deg γ = p + q → (Finset.univ.filter fun ab : C.ι × C.ι =>
          C.deg ab.1 = p ∧ C.deg ab.2 = q ∧ Δ (ab, γ) ≠ 0).card ≤ w) →
        (∀ α β : C.ι, C.deg α = p → C.deg β = q →
          (Finset.univ.filter fun γ : C.ι => Δ ((α, β), γ) ≠ 0).card ≤ w) →
        OutputSparse P.toCochainProduct p q w) ∧
      (∀ (p q : ℤ) (w : ℕ),
        (∀ α : C.ι, C.deg α = p → (Finset.univ.filter fun β : C.ι =>
          C.deg β = q ∧ ∃ γ : C.ι, Δ ((α, β), γ) ≠ 0).card ≤ w) →
        (∀ β : C.ι, C.deg β = q → (Finset.univ.filter fun α : C.ι =>
          C.deg α = p ∧ ∃ γ : C.ι, Δ ((α, β), γ) ≠ 0).card ≤ w) →
        InputSparse P.toCochainProduct p q w) := by sorry

end ChainMapHierarchy
