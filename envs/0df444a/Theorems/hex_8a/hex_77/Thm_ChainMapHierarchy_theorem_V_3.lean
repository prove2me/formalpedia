-- Prove2me | Theorems.hex_8a.hex_77.Thm_ChainMapHierarchy_theorem_V_3
-- name    : ChainMapHierarchy.theorem_V_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:20.719572+00:00
-- url     : https://prove2.me/theorems/8a77b65a-fed6-52c7-96ea-0e21490791b6
-- title:
--   Theorem V.3 — copy-cup gates are logical gates
-- statement:
--   Let $C$ be a based binary complex with a cup product. Place qubits on $B(C^k)$, i.e. use the code $C[-k]$ ($k=1$ in Eq. (244)), and take $\ell=n+1$ code blocks. For every $\ell k$-cycle $M$ (an $\ell$-cycle when $k=1$), the unitary $U^\smile_{C^{\ell-1}Z}[M]$ of Eq. (244) preserves the joint code space and performs a logical gate. On the logical basis state $|\Psi_{\gamma_1,\dots,\gamma_\ell}\rangle$ of Eq. (245), labeled by $k$-cocycles $\gamma_j$, it multiplies by $(-1)^{I_M(\{\gamma_j\})}$ (Eq. (247)).
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the first clause ($k=1$, an $\ell$-cycle) and the clause "similar gates on $C[-k]$ ... with an $\ell k$-cycle" → one statement for every integer $k$; reason: the case $k=1$ is the first clause
--   - reading: "performs a logical gate" → preserves the joint code space and acts as $(-1)^{I_M(\{\gamma_j\})}$ on the states of Eq. (245); reason: the proof establishes exactly Eq. (247) on these states, which span the code space
--   - encoding: the states of Eq. (245) (sum over all $a_j\in C^{k-1}$) → the uniform superposition over the coset $\gamma_j+\operatorname{im}d$ in each block (unnormalized); reason: the two differ by a positive multiplicity factor
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem V.3, p. 50

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem V.3** (Copy-cup gates), arXiv:2609.02999v1, p. 50.

Let `C` be a based binary (co)chain complex with a cup product, place qubits on `B(C^k)` (the
code `C[-k]`; `k = 1` in Eq. (244)) and take `ℓ = n + 1` blocks. For every `ℓk`-cycle `M` (an
`ℓ`-cycle when `k = 1`), the unitary `U^⌣_{C^{ℓ-1}Z}[M]` of Eq. (244) preserves the joint code space
and performs a logical gate: on the logical basis state `|Ψ_{γ_1,…,γ_ℓ}⟩` of Eq. (245) labeled by
`k`-cocycles `γ_j` it multiplies by `(-1)^{I_M({γ_j})}` (Eq. (247)). -/
theorem theorem_V_3 (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ) (k : ℤ)
    (M : C.ι → ZMod 2) (hM : M ∈ C.cycles (((n : ℤ) + 1) * k)) :
    Preserves (copyCupGate C P.toCochainProduct n k M) (jointCodeSpace fun _ => cupCode C k) ∧
    ∀ γ : Fin (n + 1) → C.ι → ZMod 2, (∀ j, γ j ∈ C.cocycles k) →
      copyCupGate C P.toCochainProduct n k M *ᵥ cupState C n k γ =
        sgn2 (invariant P.toCochainProduct n γ M) • cupState C n k γ := by sorry

end ChainMapHierarchy
