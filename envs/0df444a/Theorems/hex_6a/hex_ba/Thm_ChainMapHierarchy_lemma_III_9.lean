-- Prove2me | Theorems.hex_6a.hex_ba.Thm_ChainMapHierarchy_lemma_III_9
-- name    : ChainMapHierarchy.lemma_III_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:16.950769+00:00
-- url     : https://prove2.me/theorems/6aba73b5-8b14-50bf-a2af-40ae4e67b7df
-- title:
--   Lemma III.9 — after the $X$ measurement the state is a mapping cone code state up to single-qubit Paulis
-- statement:
--   In the surgery circuit of Eq. (33) for a chain map $\varphi:C[-1]^\bullet\to D_\bullet$ (a $(-1)$-cycle of $[C^\bullet,D_\bullet]$), start from a hypergraph cluster state of $C$ and a code state of $D$, apply $U^\varphi_{CZ}$, and measure the qubits $B(C_{-1})$ in the $X$ basis. For every outcome string there is a product $X_aZ_b$ of single-qubit Pauli operators on $B(C_0)\sqcup B(D_0)$ such that $X_aZ_b$ applied to the post-measurement state gives a joint $+1$ eigenstate of the mapping cone stabilizers of Eq. (37): $X^C_{d_0v}Z^D_{\varphi_0(v)}$, $Z^C_{\partial_1p}$, $Z^D_{\partial_1q}$ and $X^D_{d_0w}Z^C_{\varphi_1^{\mathsf T}(w)}$.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based"; the code only involves degrees $-1,0,1$, and truncating complexes to the degrees $[-K,K]$ ($K\ge1$) keeps the code, its (co)homology in degree $0$ and every chain map, so the bounded statement implies the general one
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: projective measurements with random outcomes; the measured ancilla qubits are left in a product state → for every outcome string, the Kraus map $\langle b_m|\otimes 1$ of the single-qubit measurements in the stated bases (unnormalized; zero-probability outcomes give the zero vector); the measured qubits are left in the product of the measured eigenstates by this model; reason: this is the standard projective-measurement model; "product state of $C$" holds by construction
--   - encoding: the hypergraph cluster state of $C$ (Definition III.6) → any vector of the joint $+1$ eigenspace of the stabilizers of Eq. (31); reason: Definition III.6 defines the state by these stabilizers; a vector of the eigenspace is a multiple of the state (the zero vector makes the claim trivial)
--   - reading: "related to the state specified by Eq. (37) by a product of local Pauli operators" → after a product $X_aZ_b$ of single-qubit Paulis the state is a joint $+1$ eigenvector of the generators of Eq. (37); reason: the proof (Appendix A 1) applies single-qubit $Z^C_e$ and $X^D_e$ corrections to obtain exactly these stabilizers
--   - reading: "the state of the system" before the circuit → a hypergraph cluster state of $C$ and any code state of $D$; reason: Eq. (33) acts on "the CSS code of interest" $D$ and the cluster state (p. 14)
--   - encoding: a chain map $\varphi:C[-1]^\bullet\to D_\bullet$ → a $(-1)$-cycle of $[C^\bullet,D_\bullet]$; reason: the same data (p. 18: "$H_j([C[2]])$ encode shifted chain maps $C[j]^\bullet\to D_\bullet$")
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Lemma III.9, p. 15 (restated p. 56)

import Mathlib
import Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Lemma III.9** (The mapping cone code), arXiv:2609.02999v1, p. 15 (restated p. 56).

In the circuit of Eq. (33) for a chain map `φ : C[-1]^• → D_•`, starting from a hypergraph cluster
state of `C` and any code state of `D`: after measuring the qubits of `B(C_{-1})` in the `X` basis,
with any outcomes `mX`, the state of the remaining qubits `B(C_0) ⊔ B(D_0)` becomes, after a
product of single-qubit Pauli operators `X_a Z_b`, a joint `+1` eigenstate of the mapping cone
stabilizers of Eq. (37). -/
theorem lemma_III_9 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (φ : (chainMapComplex C D).ι → ZMod 2) (hφ : φ ∈ (chainMapComplex C D).cycles (-1))
    (ψa : State (ClusterQ C)) (hψa : ψa ∈ clusterSpace C)
    (ψ : State D.Qubit) (hψ : ψ ∈ D.codeSpace) (mX : Cfg (C.BasisAt (-1))) :
    ∃ a b : C.Qubit ⊕ D.Qubit → ZMod 2, ∀ O ∈ mappingConeStabilizers C D φ,
      O *ᵥ (pauliOp a b *ᵥ measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa ψ)) =
        pauliOp a b *ᵥ measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa ψ) := by sorry

end ChainMapHierarchy
