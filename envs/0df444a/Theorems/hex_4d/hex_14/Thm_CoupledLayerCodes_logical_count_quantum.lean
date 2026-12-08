-- Prove2me | Theorems.hex_4d.hex_14.Thm_CoupledLayerCodes_logical_count_quantum
-- name    : CoupledLayerCodes.logical_count_quantum
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:23.580243+00:00
-- url     : https://prove2.me/theorems/4d14b9a2-d9a4-54c8-9eb6-8742d8068a46
-- title:
--   Logical count of the quantum CSS coupled-layer code: redundancies (A4), (A5), (A9)–(A12) and $k=(\mathrm{A1})+(\mathrm{A6})+(\mathrm{A7})+(\mathrm{A8})$
-- statement:
--   For valid CSS coupled-layer data on finite bases with both codes quantum, under assumptions 1 and 2, the code $\mathcal S=\langle\alpha(e_x,a_2),\beta(e_z,b_2),\xi(a_1,q_2),\zeta(b_1,q_2)\rangle$ of Fig. 7 satisfies:
--   1. the total space of redundancies is $(\mathrm{A4})\oplus(\mathrm{A5})\oplus(\mathrm{A9})\oplus(\mathrm{A10})\oplus(\mathrm{A11})\oplus(\mathrm{A12})$: the redundancies among the X-stabilizers have dimension $(\mathrm{A4})+(\mathrm{A10})+(\mathrm{A11})$ and those among the Z-stabilizers $(\mathrm{A5})+(\mathrm{A9})+(\mathrm{A12})$, with $(\mathrm{A9})=\mathrm{Ker}\,\epsilon_z\otimes B_2$ and $\mathrm{Ker}\,\epsilon'_z/\mathrm{Ker}\,\epsilon_z\otimes\mathrm{Ker}\,d_2$, $(\mathrm{A10})=(\mathrm{Ker}\,\delta_1\cap\mathrm{Ker}\,\delta'_1)\otimes Q_2$ and $\frac{\mathrm{Ker}\,\delta_1}{\mathrm{Ker}\,\delta_1\cap\mathrm{Ker}\,\delta'_1}\otimes\mathrm{Ker}\,d_2^T$, $(\mathrm{A11})=(\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\cap\mathrm{Im}\,\delta_1)\otimes\mathrm{Im}\,\delta_2$, $(\mathrm{A12})=(\epsilon_z(\mathrm{Ker}\,\epsilon'_z)\cap\mathrm{Im}\,d_1)\otimes\mathrm{Im}\,d_2$;
--   2. (A3) holds: $k=n-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z=\dim(\mathrm{A1})+\dim(\mathrm{A6})+\dim(\mathrm{A7})+\dim(\mathrm{A8})$ with $(\mathrm{A6})=\mathrm{Ker}\,\epsilon_z'^T\otimes B_2/\mathrm{Im}\,d_2^T$, $(\mathrm{A7})=\frac{\mathrm{Ker}\,d_1^T\otimes\mathrm{Ker}\,d_2^T}{\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\otimes\mathrm{Im}\,\delta_2+\mathrm{Im}\,\delta_1\otimes\mathrm{Ker}\,d_2^T}$, $(\mathrm{A8})=\frac{\mathrm{Ker}\,\delta_1^T}{\epsilon_z(\mathrm{Ker}\,\epsilon'_z)+\mathrm{Im}\,d_1}\otimes\mathrm{Im}\,d_2$, so $(\mathrm{A1})\oplus(\mathrm{A6})\oplus(\mathrm{A7})\oplus(\mathrm{A8})$ is a maximal set of logical operators.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: "a maximal set of logical operators in H is (A1) ⊕ (A6) ⊕ (A7) ⊕ (A8), which needs to be checked against (A3)"; "the total space of redundancies is (A4) ⊕ … ⊕ (A12)" → k = dim (A1) + dim (A6) + dim (A7) + dim (A8), and the X- and Z-redundancy spaces have dimensions (A4)+(A10)+(A11) and (A5)+(A9)+(A12); reason: the paper verifies maximality through the count (A3), writing each space for its dimension (pp. 32–33); (A4), (A10), (A11) involve only X-stabilizers and (A5), (A9), (A12) only Z-stabilizers (p. 32)
--   - encoding: dimensions of the quotients (A7), (A8) → (A7) via dim(U⊗V + U′⊗V′) = dim U dim V + dim U′ dim V′ − dim(U∩U′) dim V for V ⊆ V′ (here Im δ₂ ⊆ Ker d₂ᵀ); (A8) via dim(Ker δ₁ᵀ) − dim(ε_z(Ker ε′_z) + Im d₁); all in ℤ; reason: standard linear algebra; (U⊗V) ∩ (U′⊗V′) = (U∩U′) ⊗ (V∩V′)
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Logical count, quantum case (Appendix A.2), p. 31 (statement and proof pp. 31-33)

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_39.hex_2d.Def_CoupledLayerCodes_Counts

namespace CoupledLayerCodes

/-- **Logical count, quantum case** (arXiv:2608.10069v1, Appendix A.2, pp. 31–33).
For valid CSS coupled-layer data with both codes quantum and assumptions 1 and 2, the code
`𝒮 = ⟨α(e_x,a₂), β(e_z,b₂), ξ(a₁,q₂), ζ(b₁,q₂)⟩` of Fig. 7 has
1. X-redundancies `(A4) ⊕ (A10) ⊕ (A11)` and Z-redundancies `(A5) ⊕ (A9) ⊕ (A12)` (dimensions), i.e.
   the total space of redundancies is `(A4) ⊕ (A5) ⊕ (A9) ⊕ (A10) ⊕ (A11) ⊕ (A12)`;
2. (A3) holds: `k = n − rank H_X − rank H_Z = dim (A1) + dim (A6) + dim (A7) + dim (A8)`, so
   `(A1) ⊕ (A6) ⊕ (A7) ⊕ (A8)` is a maximal set of logical operators. -/
theorem logical_count_quantum {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [Fintype Ex] [Fintype Qx] [Fintype Ez] [Fintype Qz]
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid)
    (h1 : D.Assumption1) (h2 : D.Assumption2) :
    D.redundX = D.dimA4 + D.dimA10 + D.dimA11 ∧ D.redundZ = D.dimA5 + D.dimA9 + D.dimA12 ∧
    D.numLogical = D.dimA1 + D.dimA6 + D.dimA7 + D.dimA8 := by sorry

end CoupledLayerCodes
