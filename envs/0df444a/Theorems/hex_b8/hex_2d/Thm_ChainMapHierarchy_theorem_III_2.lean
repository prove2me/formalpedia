-- Prove2me | Theorems.hex_b8.hex_2d.Thm_ChainMapHierarchy_theorem_III_2
-- name    : ChainMapHierarchy.theorem_III_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:34:04.986768+00:00
-- url     : https://prove2.me/theorems/b82d929d-636e-5271-a973-a94600836df3
-- title:
--   Theorem III.2 — the CSS generators of a based complex commute; sparse ⇒ LDPC
-- statement:
--   Let $C$ be a based chain complex over $\mathbb F_2$, with qubits indexed by $B(C_0)$. The stabilizer generators $Z_{\partial_1p}$ ($p\in B(C_1)$) and $X_{d_0v}$ ($v\in B(C_{-1})$) of Eq. (16) commute pairwise, and their joint $+1$ eigenspace is the CSS code of $C$. If every row and column of $\partial$ has at most $w$ nonzero entries, then every generator has weight at most $w$, and every qubit $e$ lies in the support of at most $2w$ generators: at most $w$ of each type.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: "sparse ... each physical qubit participates in only O(1) generators" (O(1), understood along families, p. 10) → every row and column of $\partial$ has $\le w$ nonzero entries ⇒ generator weights $\le w$ and $\le 2w$ generators per qubit; reason: the paper reads O(1) along families (p. 10); the explicit bound implies the family statement
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.2, p. 11

import Mathlib
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.2** ((qLDPC) CSS codes from (sparse) based chain complexes), arXiv:2609.02999v1,
p. 11.

For a based chain complex `C` over `𝔽₂` with qubits `B(C_0)`: the elementary stabilizer generators
`Z_{∂_1 p}` (`p ∈ B(C_1)`) and `X_{d_0 v}` (`v ∈ B(C_{-1})`) of Eq. (16) commute. If every row and
column of `∂` has at most `w` nonzero entries (sparse), then every generator has weight at most
`w` and every qubit lies in the support of at most `2w` generators (`w` of each type): the CSS code
is LDPC. -/
theorem theorem_III_2 (C : F2Complex) (hC : C.IsChainComplex) :
    (∀ z ∈ C.zChecks, ∀ x ∈ C.xChecks, zOp z * xOp x = xOp x * zOp z) ∧
    ∀ w : ℕ, C.IsSparse w →
      (∀ z ∈ C.zChecks, (Finset.univ.filter fun e => z e ≠ 0).card ≤ w) ∧
      (∀ x ∈ C.xChecks, (Finset.univ.filter fun e => x e ≠ 0).card ≤ w) ∧
      (∀ e : C.Qubit,
        (Finset.univ.filter fun p : C.ι => C.deg p = 1 ∧ C.bd e.1 p ≠ 0).card +
          (Finset.univ.filter fun v : C.ι => C.deg v = -1 ∧ C.bd v e.1 ≠ 0).card ≤ 2 * w) := by sorry

end ChainMapHierarchy
