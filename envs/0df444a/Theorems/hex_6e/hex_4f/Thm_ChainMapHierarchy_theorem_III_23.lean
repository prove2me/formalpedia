-- Prove2me | Theorems.hex_6e.hex_4f.Thm_ChainMapHierarchy_theorem_III_23
-- name    : ChainMapHierarchy.theorem_III_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:42:24.003005+00:00
-- url     : https://prove2.me/theorems/6e4f362f-2ffb-55c5-b4c8-21d75e1b0c0a
-- title:
--   Theorem III.23 — non-Abelian surgery: $H_{-1}([C[\ell]])$ labels logical $C^{\ell-2}Z$ measurements (corrected: circuit of Eq. (93); exhaustiveness needs $\dim H^{-1}$ of the ancilla large enough)
-- statement:
--   Let $\ell=n+2\ge2$ and let $C_{(i_1)},\dots,C_{(i_\ell)}$ be based chain complexes over $\mathbb F_2$. The ancilla $C_{(i_\ell)}$, the outer leg of $[C[\ell]]=[C_{(i_\ell)}^\bullet,[C[\ell-1]]_\bullet]$, is prepared in any hypergraph cluster state. The other codes carry logical bases, and $\{[c_i]\}$ is a basis of $H^{-1}(C_{(i_\ell)})$ with cocycle representatives $c_i$.
--   1. Take any $(-1)$-cycle $\varphi$ of $[C[\ell]]$. Run the circuit of Eq. (93): $U^\varphi_{C^{\ell-1}Z}$, then the $X$ measurement of $B((C_{(i_\ell)})_{-1})$ and the $Z$ measurement of $B((C_{(i_\ell)})_0)$. Follow it by an outcome-dependent correction $X_aZ_b\,U^\psi_{C^{\ell-2}Z}$, where $\psi$ is a $0$-chain of $[C[\ell-1]]$ (Eq. (A27)). This measures the logical gates $C^{\ell-2}\bar Z_{\varphi_*([c_i])}$ (Eq. (94)): for every outcome string the corrected state is $c\,|\bar s\rangle$ if $|\bar s\rangle$ is in the joint eigenspace with eigenvalues $(-1)^{\lambda_i}$, and $0$ otherwise. Homologous $(-1)$-cycles measure the same logical gates.
--   2. Exhaustiveness: every list $T_1,\dots,T_r$ of logical $C^{\ell-2}\bar Z$ gates on the other codes whose span has dimension at most $\dim H^{-1}(C_{(i_\ell)})$ is measured by the circuit of Eq. (93) for some $(-1)$-cycle $\varphi$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - encoding: projective measurements with random outcomes; the measured ancilla qubits are left in a product state → for every outcome string, the Kraus map $\langle b_m|\otimes 1$ of the single-qubit measurements in the stated bases (unnormalized; zero-probability outcomes give the zero vector); the measured qubits are left in the product of the measured eigenstates by this model; reason: this is the standard projective-measurement model; "product state of $C$" holds by construction
--   - encoding: the hypergraph cluster state of $C$ (Definition III.6) → any vector of the joint $+1$ eigenspace of the stabilizers of Eq. (31); reason: Definition III.6 defines the state by these stabilizers; a vector of the eigenspace is a multiple of the state (the zero vector makes the claim trivial)
--   - reading: the gadget "performs the logical action" $\prod_{L_\ell}M(C^{\ell-2}Z_{\varphi_*(L_\ell)})$ with corrections left implicit → after an outcome-dependent correction $X_aZ_b\,U^\psi_{C^{\ell-2}Z}$ ($\psi$ a $0$-chain of $[C[\ell-1]]$) the branch is the projection onto the eigenvalue pattern; reason: Appendix A 3 corrects with $U^\psi_{C^{\ell-2}Z}$, $\partial\psi=\varphi(r)$ (Eq. (A27)); for $\ell=2$ this is the Pauli correction of Theorem III.8
--   - encoding: "if the gadgets of two $(-1)$-cycles act differently, they are in different homology classes" → homologous $(-1)$-cycles give the same measured logical tensors $\varphi_*([c_i])$; reason: the contrapositive; the measured logical gates are determined by these tensors
--   - correction: clause (2): "a quantum circuit of the form of Eq. (94)" → the circuit of Eq. (93); reason: Eq. (94) is the logical action and Eq. (93) the circuit, as clause (1) says ("implemented via the quantum circuit in Eq. (93)")
--   - correction: clause (2): every logical $C^{\ell-2}Z$ measurement pattern is performed → every list of logical $C^{\ell-2}\bar Z$ gates whose span has dimension $\le\dim H^{-1}(C_{(i_\ell)})$ is measured; reason: the gadget measures the image of $H^{-1}(C_{(i_\ell)})$, of dimension at most $\dim H^{-1}(C_{(i_\ell)})$; the proof (p. 60) requires that "the dimension of $H^{-1}(C_{(1)})$ is large enough". Counterexample to the printed clause: $H^{-1}(C_{(i_\ell)})=0$ and any nontrivial logical gate. The excluded cases are exactly those with too small $H^{-1}$
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Theorem III.23, p. 28 (restated p. 58)

import Mathlib
import Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Theorem III.23** (Non-Abelian surgery and the chain map hierarchy), arXiv:2609.02999v1,
p. 28 (restated p. 58); clause (2) corrected.

Let `ℓ = n + 2 ≥ 2`, let `C = (C_(i1), …, C_(iℓ))` be based chain complexes over `𝔽₂`, with the
ancilla `C_(iℓ)` (the outer leg of `[C[ℓ]] = [C_(iℓ)^•, [C[ℓ-1]]_•]`) prepared in any state
`ψ_anc` of its hypergraph cluster state space, logical bases `LB j` of the other codes
`C[ℓ-1]_{∖ℓ}`, and a basis `{[c_i]}` of `H^{-1}(C_(iℓ))` with cocycle representatives `c_i`.
1. For every `(-1)`-cycle `φ` of `[C[ℓ]]`, the circuit of Eq. (93) (`U^φ_{C^{ℓ-1}Z}`, then `X`
   measurement of `B(C_(iℓ),-1)` and `Z` measurement of `B(C_(iℓ),0)`), followed by an
   outcome-dependent correction `X_a Z_b U^{ψ}_{C^{ℓ-2}Z}` (`ψ` a `0`-chain of `[C[ℓ-1]]`,
   Eq. (A27)), measures the logical `C^{ℓ-2}Z̄` gates `C^{ℓ-2}Z̄_{φ_*([c_i])}` (Eq. (94)): for every
   outcome string the corrected post-measurement state is `c |s̄⟩` if `|s̄⟩` lies in the joint
   eigenspace with eigenvalues `(-1)^{λ_i}`, and `0` otherwise. Homologous `(-1)`-cycles measure the
   same logical gates (gadgets acting differently lie in different classes of `H_{-1}([C[ℓ]])`).
2. Exhaustiveness (corrected): every list of logical `C^{ℓ-2}Z̄` gates `T_1, …, T_r` on the codes
   `C[ℓ-1]_{∖ℓ}` whose span has dimension at most `dim H^{-1}(C_(iℓ))` is measured by the circuit of
   Eq. (93) for some `(-1)`-cycle `φ`. -/
theorem theorem_III_23 (n : ℕ) (C : Fin (n + 2) → F2Complex) (hC : ∀ j, (C j).IsChainComplex)
    (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc))
    (cb : CohomBasis (C (Fin.last (n + 1))) (-1))
    (ψa : State (ClusterQ (C (Fin.last (n + 1)))))
    (hψa : ψa ∈ clusterSpace (C (Fin.last (n + 1)))) :
    -- (1) the gadget of a `(-1)`-cycle measures the logical gates `C^{ℓ-2}Z̄_{φ_*([c_i])}`
    (∀ φ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2,
      φ ∈ (iterHom (n + 1) C).cycles (-1) →
      ∀ (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1))) (mZ : Cfg (C (Fin.last (n + 1))).Qubit),
        ∃ (ψc : (iterHom n fun j => C j.castSucc).ι → ZMod 2)
          (a b : (JQ fun j : Fin (n + 1) => C j.castSucc) → ZMod 2)
          (lam : Fin cb.k → ZMod 2) (c : ℂ),
          ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
            pauliOp a b *ᵥ (codeGate n (fun j => C j.castSucc) ψc *ᵥ
              measureAncZ mZ (measureAncX mX
                (surgeryMCZ n C φ *ᵥ surgInit ψa (jointLogState LB s)))) =
              (if ∀ i, multilinPhase
                  (logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i))) s = lam i
                then c else 0) • jointLogState LB s) ∧
    (∀ φ ψ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2,
      φ ∈ (iterHom (n + 1) C).cycles (-1) → ψ ∈ (iterHom (n + 1) C).cycles (-1) →
      φ - ψ ∈ (iterHom (n + 1) C).boundaries (-1) →
        ∀ i α, logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i)) α =
          logTensor n (fun j => C j.castSucc) LB (applyMap ψ (cb.xrep i)) α) ∧
    -- (2) exhaustiveness, with the dimension condition on `H^{-1}` of the ancilla
    (∀ (r : ℕ) (T : Fin r → (∀ j : Fin (n + 1), Fin (LB j).k) → ZMod 2),
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range T)) ≤ cb.k →
      ∃ φ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2,
        φ ∈ (iterHom (n + 1) C).cycles (-1) ∧
        ∀ (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1))) (mZ : Cfg (C (Fin.last (n + 1))).Qubit),
          ∃ (ψc : (iterHom n fun j => C j.castSucc).ι → ZMod 2)
            (a b : (JQ fun j : Fin (n + 1) => C j.castSucc) → ZMod 2)
            (lam : Fin r → ZMod 2) (c : ℂ),
            ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
              pauliOp a b *ᵥ (codeGate n (fun j => C j.castSucc) ψc *ᵥ
                measureAncZ mZ (measureAncX mX
                  (surgeryMCZ n C φ *ᵥ surgInit ψa (jointLogState LB s)))) =
                (if ∀ i, multilinPhase (T i) s = lam i then c else 0) • jointLogState LB s) := by sorry

end ChainMapHierarchy
