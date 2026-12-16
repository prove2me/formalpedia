-- Prove2me | Theorems.hex_d9.hex_2a.Thm_DenserPlanarSC_lemma_5
-- name    : DenserPlanarSC.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:43.987513+00:00
-- url     : https://prove2.me/theorems/d92a66c2-c3cd-5225-a6de-e8fe4e7dca88
-- title:
--   Lemma 5 — multiplexed $R_Z$ from one $b$-bit adder conjugated by $2b$ CNOTs
-- statement:
--   Let $b>0$ and let $A$ be any $b$-bit quantum-quantum adder on $(a,\mathcal F)$. The circuit
--   $$\Big(\bigotimes_{j=0}^{b-1}\mathrm{CNOT}_{c,\mathcal F_j}\Big)\cdot A_{a,\mathcal F}\cdot\Big(\bigotimes_{j=0}^{b-1}\mathrm{CNOT}_{c,\mathcal F_j}\Big),$$
--   which uses a single $b$-bit adder, acts on every state $v$ of the address register $a$ and the qubit $c$, with the phase-gradient register in $|\mathcal F_b\rangle$, as the multiplexed rotation $MR_Z$ with angles $\theta_x=2\pi x/2^b$, leaving $|\mathcal F_b\rangle$ unchanged. In particular, for every $x\in[0,2^b)$ and every qubit state $|\psi\rangle_c$ it maps $|x\rangle_a|\mathcal F_b\rangle_{\mathcal F}|\psi\rangle_c$ to $|x\rangle_a|\mathcal F_b\rangle_{\mathcal F}\otimes\exp\!\big(i\tfrac{2\pi x}{2^b}Z_c\big)|\psi\rangle_c$ (E4), (E6).
--
--   Differences from the source:
--   - reading: $MR_{Z\,a,c}|x\rangle|\mathcal F_b\rangle\otimes I_c=|x\rangle|\mathcal F_b\rangle\otimes\exp(i\frac{2\pi x}{2^b}Z_c)$ "can be implemented using a single $b$-bit adder" → the circuit of (E6) (one adder conjugated by the $b$ CNOTs from $c$ onto $\mathcal F$), for every adder, equals $MR_Z(2\pi x/2^b)$ with $|\mathcal F_b\rangle$ untouched; reason: (E6) is the paper's implementation; the clause is a circuit identity
--   - encoding: fixed $x\in[0,2^b)$ and the operator identity on $c$ → every vector $v$ of the address register and qubit $c$; reason: by linearity equivalent to the identity for every $x$ and every $|\psi\rangle_c$
--   - encoding: $b$-qubit registers in binary; CNOT fan → values $0,\dots,2^b-1$; the fan maps $j\mapsto2^b-1-j$; reason: flipping all $b$ bits of $j$ is $2^b-1-j$
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Lemma 5, p. 87

import Mathlib
import Definitions.hex_37.hex_f2.Def_DenserPlanarSC_PhaseGradient
import Definitions.hex_12.hex_98.Def_DenserPlanarSC_MultiplexedRotation

set_option autoImplicit false

noncomputable section

open Matrix

namespace DenserPlanarSC

/-- **Lemma 5** (Multiplexed `R_Z` by phase gradient adder), arXiv:2605.30455v1, p. 87,
eqs. (E4)-(E6).

For every `b > 0` and every `b`-bit adder `A`, the circuit
`(⊗_j CNOT_{c,F_j}) · A_{a,F} · (⊗_j CNOT_{c,F_j})` — a single adder and `2b` CNOTs — acts on
`|·⟩_a |F_b⟩_F |·⟩_c` as the multiplexed rotation `MR_Z` with angles `θ_x = 2πx/2^b`, leaving
`|F_b⟩_F` unchanged: for every state `v` of the address and the qubit `c`,
`circuit (v with |F_b⟩) = (MRZ(θ) v) with |F_b⟩`. On `v = |x⟩_a|ψ⟩_c` this is
`|x⟩_a|F_b⟩_F ⊗ exp(i(2πx/2^b)Z_c)|ψ⟩_c`, eq. (E4), for every `x ∈ [0, 2^b)`. -/
theorem lemma_5 (b : ℕ) (hb : 0 < b)
    (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) (hA : IsAdder b A)
    (v : Fin (2 ^ b) × Bool → ℂ) :
    (cnotFan b * adderOnAFC b A * cnotFan b) *ᵥ withF b v =
      withF b (mrz (gradAngle b) *ᵥ v) := by sorry

end DenserPlanarSC
