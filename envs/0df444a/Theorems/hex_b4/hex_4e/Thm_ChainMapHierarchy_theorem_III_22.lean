-- Prove2me | Theorems.hex_b4.hex_4e.Thm_ChainMapHierarchy_theorem_III_22
-- name    : ChainMapHierarchy.theorem_III_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:50.302645+00:00
-- url     : https://prove2.me/theorems/b44e4a50-dff7-5653-9c3a-c14b96c25c6c
-- title:
--   Theorem III.22 — $H_0([C[\ell]])$ labels exactly the logical $C^{\ell-1}Z$ gates; sparse ⇒ depth $\le\ell(w-1)+1$
-- statement:
--   Let $\ell=n+1\ge1$, and let $C_{(i_1)},\dots,C_{(i_\ell)}$ be based chain complexes over $\mathbb F_2$ with logical bases. Let $[C[\ell]]=[C_{(i_\ell)}^\bullet,[\cdots[C_{(i_2)}^\bullet,C_{(i_1)\bullet}]]]$ ($C^{\ell-1}Z$-type orientation).
--   1. For every $0$-cycle $\varphi$ of $[C[\ell]]$, the circuit $U^\varphi_{C^{\ell-1}Z}$ of Eq. (70) preserves the joint code space and implements $\prod(C^{\ell-1}\bar Z_{L_\ell,\dots,L_1})^{\varphi_*^{L_1\cdots L_\ell}}$ (Eq. (80)). On the logical basis state $|\bar s_1,\dots,\bar s_\ell\rangle$ it multiplies by $(-1)^{\sum\varphi_*^{L_1\cdots L_\ell}s_{1,L_1}\cdots s_{\ell,L_\ell}}$, where $\varphi_*$ is the all-degree-zero logical tensor of Eq. (79).
--   2. $0$-cycles in the same class of $H_0([C[\ell]])$ act identically on the code space, so circuits with different logical action lie in different classes.
--   3. If the sparsity degree $\Delta(\varphi)$ of Eq. (73) is at most $w$, then $U^\varphi_{C^{\ell-1}Z}$ is a circuit of physical $C^{\ell-1}Z$ gates of depth at most $\ell(w-1)+1$ (Eq. (74)).
--   4. Exhaustiveness: for every tensor $T^{L_1\cdots L_\ell}$ over the logical bases, some $0$-cycle $\varphi$ has $U^\varphi_{C^{\ell-1}Z}$ implementing $\prod(C^{\ell-1}\bar Z_{L_\ell,\dots,L_1})^{T^{L_1\cdots L_\ell}}$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the constituent complexes are sparse → no sparsity hypothesis on the constituent complexes; reason: for one finite complex sparsity is no condition (every finite matrix has bounded row and column weights); the O(1) clauses are carried by explicit hypotheses on the chain or chain map
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - encoding: "if two physical circuits act differently on logical qubits, they are labeled by different homology classes" → homologous $0$-cycles act identically on the joint code space; reason: the contrapositive
--   - reading: "$\varphi$ a sparse tensor ⇒ transversal, i.e. constant depth" (O(1), understood along families, p. 10) → $\Delta(\varphi)\le w$ ⇒ depth $\le\ell(w-1)+1$ with physical $C^{\ell-1}Z$ gates; reason: the bound of Eq. (74); it implies the family statement
--   - reading: "any logical $C^{\ell-1}Z$-type action on the constituent logical qubits" → any product $\prod(C^{\ell-1}\bar Z_{L_\ell,\dots,L_1})^{T^{L_1\cdots L_\ell}}$, i.e. any tensor $T$ over the logical bases; reason: these are the logical actions of the form of Eq. (80) (pp. 26-27)
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.22, p. 26

import Mathlib
import Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.22** (Non-Clifford unitary logic and homology in the chain map hierarchy),
arXiv:2609.02999v1, p. 26.

Let `ℓ = n + 1 ≥ 1`, let `C = (C_(i1), …, C_(iℓ))` be based chain complexes over `𝔽₂` with logical
bases `LB j`, and let `[C[ℓ]] = [C_(iℓ)^•, [⋯ [C_(i2)^•, C_(i1)•]]]` (`C^{ℓ-1}Z`-type orientation).
1. Every `0`-cycle `φ` of `[C[ℓ]]` gives a circuit `U^φ_{C^{ℓ-1}Z}` (Eq. (70)) that preserves the
   joint code space and implements `∏ (C^{ℓ-1}Z̄_{L_ℓ,…,L_1})^{φ_*^{L_1⋯L_ℓ}}` (Eq. (80)): on the
   logical basis state `|s̄_1, …, s̄_ℓ⟩` it multiplies by
   `(-1)^{Σ φ_*^{L_1⋯L_ℓ} s_{1,L_1} ⋯ s_{ℓ,L_ℓ}}`, where `φ_*` is the all-degree-zero logical tensor
   of `φ` (Eq. (79)).
   Consequently, `0`-cycles in the same class of `H_0([C[ℓ]])` act identically on the code space
   (circuits with different logical action lie in different classes).
   If the sparsity degree `Δ(φ)` (Eq. (73)) is at most `w` (sparse tensor, Definition III.21),
   `U^φ_{C^{ℓ-1}Z}` is a circuit of physical `C^{ℓ-1}Z` gates of depth at most `ℓ(w - 1) + 1`
   (Eq. (74)): constant depth.
2. Exhaustiveness: for every logical `C^{ℓ-1}Z`-type action, i.e. every tensor `T^{L_1⋯L_ℓ}` over
   the logical bases, some `0`-cycle `φ` has `U^φ_{C^{ℓ-1}Z}` implementing
   `∏ (C^{ℓ-1}Z̄_{L_ℓ,…,L_1})^{T^{L_1⋯L_ℓ}}`. -/
theorem theorem_III_22 (n : ℕ) (C : Fin (n + 1) → F2Complex) (hC : ∀ j, (C j).IsChainComplex)
    (LB : ∀ j, LogicalBasis (C j)) :
    (∀ φ ∈ (iterHom n C).cycles 0,
      Preserves (codeGate n C φ) (jointCodeSpace C) ∧
      ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
        codeGate n C φ *ᵥ jointLogState LB s =
          sgn2 (multilinPhase (logTensor n C LB φ) s) • jointLogState LB s) ∧
    (∀ φ ∈ (iterHom n C).cycles 0, ∀ ψ ∈ (iterHom n C).cycles 0,
      φ - ψ ∈ (iterHom n C).boundaries 0 →
        ∀ v ∈ jointCodeSpace C, codeGate n C φ *ᵥ v = codeGate n C ψ *ᵥ v) ∧
    (∀ φ ∈ (iterHom n C).cycles 0, ∀ w : ℕ, sparsityDegree n C φ ≤ w →
      HasDepthAtMost (IsMCZGateExactly (n + 1)) ((n + 1) * (w - 1) + 1) (codeGate n C φ)) ∧
    (∀ T : (∀ j, Fin (LB j).k) → ZMod 2, ∃ φ ∈ (iterHom n C).cycles 0,
      ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
        codeGate n C φ *ᵥ jointLogState LB s = sgn2 (multilinPhase T s) • jointLogState LB s) := by sorry

end ChainMapHierarchy
