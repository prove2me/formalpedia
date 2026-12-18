-- Prove2me | Theorems.hex_80.hex_40.Thm_ChainMapHierarchy_lemma_V_4
-- name    : ChainMapHierarchy.lemma_V_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:46:21.654905+00:00
-- url     : https://prove2.me/theorems/80409f58-8826-5f37-9266-f0bf5aaceed9
-- title:
--   Lemma V.4 — partial input/output sparsity gives constant-depth copy-cup gates
-- statement:
--   There is a function $F$ with the following property. Let $C$ be a based binary complex with a cup product, $\ell=n+1$, $M$ an $\ell$-cycle and $s\in\mathbb N$. Suppose the cup product is input sparse in degrees $1$ and $q$ for $1\le q\le\ell-1$, and output sparse in degrees $1$ and $q'$ for $1\le q'\le\ell-2$, all with bound $s$. Then the copy-cup gate of Eq. (244) is a circuit of physical $C^{\ell-1}Z$ gates of depth at most $F(n,s)$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: "input sparse ... output sparse ... can be implemented in constant depth" (O(1), understood along families, p. 10) → sparsity counts $\le s$ ⇒ depth $\le F(\ell-1,s)$ for one function $F$ fixed before all complexes; reason: O(1) is uniform along families (p. 10); the function is quantified first, so the bound does not depend on the complex
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Lemma V.4, p. 50

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Lemma V.4**, arXiv:2609.02999v1, p. 50.

There is a function `F` such that for every based binary (co)chain complex `C` with a cup product,
every `ℓ = n + 1`, every `ℓ`-cycle `M` and every `s`: if the cup product is input sparse in degrees
`1` and `q` for `1 ≤ q ≤ ℓ - 1` and output sparse in degrees `1` and `q'` for `1 ≤ q' ≤ ℓ - 2`, all
with bound `s`, then the copy-cup gate of Eq. (244) is a circuit of physical `C^{ℓ-1}Z` gates of
depth at most `F(n, s)`: constant depth. -/
theorem lemma_V_4 :
    ∃ F : ℕ → ℕ → ℕ, ∀ (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ)
      (M : C.ι → ZMod 2) (hM : M ∈ C.cycles ((n : ℤ) + 1)) (s : ℕ),
      (∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) → InputSparse P.toCochainProduct 1 q s) →
      (∀ q : ℤ, 1 ≤ q → q ≤ (n : ℤ) - 1 → OutputSparse P.toCochainProduct 1 q s) →
        HasDepthAtMost (IsMCZGateExactly (n + 1)) (F n s)
          (copyCupGate C P.toCochainProduct n 1 M) := by sorry

end ChainMapHierarchy
