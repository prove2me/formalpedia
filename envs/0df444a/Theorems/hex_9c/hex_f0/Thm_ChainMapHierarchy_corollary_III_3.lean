-- Prove2me | Theorems.hex_9c.hex_f0.Thm_ChainMapHierarchy_corollary_III_3
-- name    : ChainMapHierarchy.corollary_III_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:35:48.089981+00:00
-- url     : https://prove2.me/theorems/9cf056f4-8cef-506f-b8cb-e140adaa7142
-- title:
--   Corollary III.3 — logical Paulis from (co)homology; $k=\dim H_0=\dim H^0$
-- statement:
--   Let $C$ be a based chain complex over $\mathbb F_2$. For every $0$-cycle $b$ and every $0$-cocycle $a$, $Z_b$ and $X_a$ preserve the code space. If $b$ is not a boundary, $Z_b$ acts non-trivially on the code space: its restriction is not a scalar multiple of the identity. Likewise, if $a$ is not a coboundary, $X_a$ acts non-trivially. The code space has complex dimension $2^k$ with $k=\dim_{\mathbb F_2}H_0(C)=\dim_{\mathbb F_2}H^0(C)$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: $Z_b$, $X_a$ "act non-trivially on the code space" → the restriction to the code space is not a scalar multiple of the identity; reason: the logical operator is non-trivial exactly when it is not $\pm$identity (or any scalar) on the code space
--   - encoding: "the number of encoded qubits is $k$" → the code space has dimension $2^k$; reason: $k$ encoded qubits means a $2^k$-dimensional code space
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Corollary III.3, p. 11

import Mathlib
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Corollary III.3** (Logical Pauli gates from (co)homology), arXiv:2609.02999v1, p. 11.

For a based chain complex `C` over `𝔽₂`: for every `0`-cycle `b` and `0`-cocycle `a`, `Z_b` and
`X_a` preserve the code space; if `b` is not a boundary (resp. `a` not a coboundary), `Z_b`
(resp. `X_a`) acts non-trivially on the code space (its restriction is not a scalar); and the code
space has dimension `2^k` with `k = dim H_0(C) = dim H^0(C)`. -/
theorem corollary_III_3 (C : F2Complex) (hC : C.IsChainComplex) :
    (∀ b ∈ C.cycles 0, Preserves (zOp (C.toQ b)) C.codeSpace) ∧
    (∀ a ∈ C.cocycles 0, Preserves (xOp (C.toQ a)) C.codeSpace) ∧
    (∀ b ∈ C.cycles 0, b ∉ C.boundaries 0 →
      ¬ ∃ c : ℂ, ∀ ψ ∈ C.codeSpace, zOp (C.toQ b) *ᵥ ψ = c • ψ) ∧
    (∀ a ∈ C.cocycles 0, a ∉ C.coboundaries 0 →
      ¬ ∃ c : ℂ, ∀ ψ ∈ C.codeSpace, xOp (C.toQ a) *ᵥ ψ = c • ψ) ∧
    Module.finrank ℂ C.codeSpace = 2 ^ Module.finrank (ZMod 2) (C.homology 0) ∧
    Module.finrank (ZMod 2) (C.homology 0) = Module.finrank (ZMod 2) (C.cohomology 0) := by sorry

end ChainMapHierarchy
