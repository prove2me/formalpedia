-- Prove2me | Theorems.hex_70.hex_9f.Thm_CoupledLayerCodes_logical_count_classical
-- name    : CoupledLayerCodes.logical_count_classical
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:17.528357+00:00
-- url     : https://prove2.me/theorems/709f6cc6-c565-53eb-8dc8-f8a32575f9ae
-- title:
--   Logical count of the classical CSS coupled-layer code: redundancies (A4), (A5) and $k=\dim(\mathrm{A1})+\dim(\mathrm{A2})$
-- statement:
--   Let $\mathrm{CSS}_1$ be a classical code in the Z basis ($A_1=\emptyset$), $\mathrm{CSS}_2$ a classical code in the X basis ($B_2=\emptyset$), all bases finite, with an X-type mapping cone (and no Z-type one), so that $\mathcal S=\langle\alpha(e_x,a_2),\zeta(b_1,q_2)\rangle$ on $Q_1\otimes Q_2\oplus Q_x\otimes A_2$. Under assumptions 1 and 2:
--   1. the redundancies between the X-stabilizers are $\mathrm{Ker}\,\epsilon_x\otimes A_2$ and $\mathrm{Ker}\,\epsilon'_x/\mathrm{Ker}\,\epsilon_x\otimes\mathrm{Ker}\,\delta_2$ (A4), and those between the Z-stabilizers are $(\mathrm{Ker}\,d_1\cap\mathrm{Ker}\,d'_1)\otimes Q_2$ and $\frac{\mathrm{Ker}\,d_1}{\mathrm{Ker}\,d_1\cap\mathrm{Ker}\,d'_1}\otimes\mathrm{Ker}\,\delta_2^T$ (A5) (the dimensions of the spaces of redundancies agree);
--   2. (A3) holds: the number of logical qubits $k=n-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z$ equals $\dim(\mathrm{A1})+\dim(\mathrm{A2})$ with $(\mathrm{A1})=\mathrm{Ker}\,\epsilon_x'^T\otimes A_2/\mathrm{Im}\,\delta_2^T$ and $(\mathrm{A2})=(\mathrm{Ker}\,d_1^T\otimes Q_2)/(\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\otimes\mathrm{Im}\,\delta_2)$, so $(\mathrm{A1})\oplus(\mathrm{A2})$ is a maximal set of logical operators.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: "(A1) ⊕ (A2) is a maximal set of logical operators", verified in the paper through (A3) "logicals = qubits − stabilizers + redundancies" → k := n − dim⟨α, ξ⟩ − dim⟨β, ζ⟩ equals dim (A1) + dim (A2); the redundancy spaces are stated through their dimensions; reason: the paper proves maximality exactly by this count, writing each space for its dimension (p. 31)
--   - encoding: dimensions of the quotients (A1), (A2) → dim Ker ε′ᵀ_x · (|A₂| − rank δ₂ᵀ) and dim Ker d₁ᵀ · |Q₂| − dim ε_x(Ker ε′_x) · rank δ₂, in ℤ; reason: Im δ₂ᵀ ⊆ A₂, ε_x(Ker ε′_x) ⊆ Ker d₁ᵀ and Im δ₂ ⊆ Q₂, so dim (U⊗V)/(U′⊗V′) = dim U dim V − dim U′ dim V′
--   - encoding: the classical case "CSS₁ classical in the Z basis, CSS₂ classical in the X basis", with only the X-type cone → A₁ = B₂ = E_z = Q_z = ∅ in the general CSS coupled-layer data, with assumptions 1 and 2 in full; reason: the Z-halves of the assumptions concern zero spaces and hold automatically
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Logical count, classical case (Appendix A.1), p. 30

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_39.hex_2d.Def_CoupledLayerCodes_Counts

namespace CoupledLayerCodes

/-- **Logical count, classical case** (arXiv:2608.10069v1, Appendix A.1, pp. 30–31).
Let `CSS₁` be a classical code in the Z basis (`A₁ = ∅`) and `CSS₂` a classical code in the X basis
(`B₂ = ∅`), with an X-type cone (no Z-type cone), so `𝒮 = ⟨α(e_x, a₂), ζ(b₁, q₂)⟩` on
`Q₁ ⊗ Q₂ ⊕ Q_x ⊗ A₂`. Under assumptions 1 and 2:
1. the redundancies between the X-stabilizers are `Ker ε_x ⊗ A₂` and `Ker ε'_x/Ker ε_x ⊗ Ker δ₂`
   (A4), those between the Z-stabilizers `(Ker d₁ ∩ Ker d'₁) ⊗ Q₂` and
   `Ker d₁/(Ker d₁ ∩ Ker d'₁) ⊗ Ker δ₂ᵀ` (A5) (dimensions);
2. (A3) holds: the number of logical qubits `k = n − rank H_X − rank H_Z` equals
   `dim (A1) + dim (A2)`, where `(A1) = Ker ε'ᵀ_x ⊗ A₂/Im δ₂ᵀ` and
   `(A2) = (Ker d₁ᵀ ⊗ Q₂)/(ε_x(Ker ε'_x) ⊗ Im δ₂)`, so `(A1) ⊕ (A2)` is a maximal set of logicals. -/
theorem logical_count_classical {Q1 B1 A2 Q2 Ex Qx : Type*} [Fintype Q1] [Fintype B1]
    [Fintype A2] [Fintype Q2] [Fintype Ex] [Fintype Qx]
    (D : CSSCLData Empty Q1 B1 A2 Q2 Empty Ex Qx Empty Empty) (hD : D.IsValid)
    (h1 : D.Assumption1) (h2 : D.Assumption2) :
    D.redundX = D.dimA4 ∧ D.redundZ = D.dimA5 ∧ D.numLogical = D.dimA1 + D.dimA2 := by sorry

end CoupledLayerCodes
