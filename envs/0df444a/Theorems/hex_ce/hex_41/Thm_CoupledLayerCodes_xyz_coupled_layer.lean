-- Prove2me | Theorems.hex_ce.hex_41.Thm_CoupledLayerCodes_xyz_coupled_layer
-- name    : CoupledLayerCodes.xyz_coupled_layer
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:23.105484+00:00
-- url     : https://prove2.me/theorems/ce415534-b5a1-5f3f-a641-2d20825578e6
-- title:
--   The quantum XYZ product of three classical codes is a coupled-layer code (corrected: printed Clifford (8) replaced by the printed $t$, $s$)
-- statement:
--   Let $\mathcal C_i$ be finite classical codes with parity checks $H_i:Q_i\to C_i$ ($i=1,2,3$). Take the Clifford-deformed hypergraph product of $\mathcal C_1,\mathcal C_2$ with stabilizers $t_{q_1c_2}=\prod_{c_1\ni q_1}X_{c_1c_2}\prod_{q_2\in c_2}Y_{q_1q_2}$, $t_{c_1q_2}=\prod_{q_1\in c_1}X_{q_1q_2}\prod_{c_2\ni q_2}Y_{c_1c_2}$; take $\mathcal C_3$ in the Z basis with the single-Z excitations $Z_{q_1q_2}$, $Z_{c_1c_2}$ and $\Gamma_z$ on $\mathcal A_z=\langle t_{q_1c_2},t_{c_1q_2},Z_{q_1q_2},Z_{c_1c_2}\rangle$ given by $\Gamma_z(t_{q_1c_2})=Z_{q_1c_2}$, $\Gamma_z(t_{c_1q_2})=Z_{c_1q_2}$, $\Gamma_z(Z_{q_1q_2})=s_{q_1q_2}$, $\Gamma_z(Z_{c_1c_2})=s_{c_1c_2}$, with $s_{q_1q_2}=\prod_{c_1\ni q_1}X_{c_1q_2}\prod_{c_2\ni q_2}Y_{q_1c_2}$, $s_{c_1c_2}=\prod_{q_1\in c_1}X_{q_1c_2}\prod_{q_2\in c_2}Y_{c_1q_2}$. Then the $t$ commute, $\Gamma_z$ preserves the commutation relations, the data form valid coupled-layer data on $QQQ\oplus CCQ\oplus QCC\oplus CQC$, and the four terms
--   $$h_{q_1q_2c_3}=s^{(c_3)}_{q_1q_2}\prod_{q_3\in c_3}Z_{q_1q_2q_3},\ h_{c_1c_2c_3}=s^{(c_3)}_{c_1c_2}\prod_{q_3\in c_3}Z_{c_1c_2q_3},\ h_{q_1c_2q_3}=t^{(q_3)}_{q_1c_2}\prod_{c_3\ni q_3}Z_{q_1c_2c_3},\ h_{c_1q_2q_3}=t^{(q_3)}_{c_1q_2}\prod_{c_3\ni q_3}Z_{c_1q_2c_3}$$
--   are precisely the stabilizers of the XYZ product of $\mathcal C_1,\mathcal C_2,\mathcal C_3$ (e.g. $h_{c_1q_2q_3}=\prod_{q_1\in c_1}X_{q_1q_2q_3}\prod_{c_2\ni q_2}Y_{c_1c_2q_3}\prod_{c_3\ni q_3}Z_{c_1q_2c_3}$), and generate its stabilizer group.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - correction: the hypergraph stabilizers in "this basis" are obtained from Eqs. (6)–(7) by the Clifford rotation (8), ∏(X+Y)/√2 on Q₁Q₂-qubits and ∏(Y+Z)/√2 on the others → the printed t_{q₁c₂}, t_{c₁q₂} and s_{q₁q₂}, s_{c₁c₂} are taken as the definitions; (8) is not used; reason: conjugation by (X+Y)/√2 sends Z to −Z, not to X, so (8) does not map the printed (6)–(7) to the printed t, s; the printed t commute (their X/Y overlaps pair up) and give the XYZ product, so nothing is excluded
--   - reading: the XYZ product "given by the following diagram" (p. 14), only one stabilizer written out → all four stabilizer types written from the diagram: the arrow label from a qubit type to a stabilizer type is the Pauli type on those qubits; reason: the printed example h_{c₁q₂q₃} fixes the reading of the diagram
--   - reading: classical codes 𝒞_i → finite index sets Q_i, C_i with parity-check matrices H_i over 𝔽₂; reason: the XYZ product of [44] is defined for finite classical codes
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, XYZ product code as a coupled-layer code (Sec. IV A), p. 14

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

namespace CoupledLayerCodes

/-- **The quantum XYZ product code as a coupled-layer code** (arXiv:2608.10069v1, Sec. IV A,
pp. 14–16). For classical codes `C_i` with parity checks `H_i : Q_i → C_i` (`i = 1, 2, 3`, finite):
the Clifford-deformed hypergraph product `⟨t_{q₁c₂}, t_{c₁q₂}⟩` is a stabilizer code, `Γ_z`
(`t_x ↦ Z_x`, `Z_{q₁q₂} ↦ s_{q₁q₂}`, `Z_{c₁c₂} ↦ s_{c₁c₂}`) preserves the commutation relations of
`𝒜_z = ⟨t_{q₁c₂}, t_{c₁q₂}, Z_{q₁q₂}, Z_{c₁c₂}⟩`, the second step (stacking along `C₃` in the Z basis)
is valid coupled-layer data, its qubits are `QQQ ⊕ CCQ ⊕ QCC ⊕ CQC`, and the four terms
`h_{q₁q₂c₃} = s^{(c₃)}_{q₁q₂} ∏_{q₃ ∈ c₃} Z_{q₁q₂q₃}`, `h_{c₁c₂c₃} = s^{(c₃)}_{c₁c₂} ∏_{q₃ ∈ c₃} Z_{c₁c₂q₃}`,
`h_{q₁c₂q₃} = t^{(q₃)}_{q₁c₂} ∏_{c₃ ∋ q₃} Z_{q₁c₂c₃}`, `h_{c₁q₂q₃} = t^{(q₃)}_{c₁q₂} ∏_{c₃ ∋ q₃} Z_{c₁q₂c₃}`
are precisely the stabilizers of the XYZ product of `C₁, C₂, C₃` (and generate its stabilizer
group). -/
theorem xyz_coupled_layer {Q1 C1 Q2 C2 Q3 C3 : Type} [Fintype Q1] [Fintype C1] [Fintype Q2]
    [Fintype C2] [Fintype Q3] [Fintype C3] (H1 : Matrix C1 Q1 (ZMod 2))
    (H2 : Matrix C2 Q2 (ZMod 2)) (H3 : Matrix C3 Q3 (ZMod 2)) :
    PairwiseCommute (hgpT H1 H2) ∧
    IsCommPreserving (xyzAlgGens H1 H2) (xyzGammaZ H1 H2) ∧
    (xyzCL H1 H2 H3).IsValid ∧ Function.Bijective (xyzQubitMap H1 H2 H3) ∧
    (∀ q1 q2 c3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hSwitch c3 (Sum.inl (q1, q2))) =
      xyzStab H1 H2 H3 (.inr (.inr (.inl (q1, q2, c3))))) ∧
    (∀ c1 c2 c3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hSwitch c3 (Sum.inr (c1, c2))) =
      xyzStab H1 H2 H3 (.inr (.inr (.inr (c1, c2, c3))))) ∧
    (∀ q1 c2 q3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hKeep (Sum.inl (q1, c2)) q3) =
      xyzStab H1 H2 H3 (.inr (.inl (q1, c2, q3)))) ∧
    (∀ c1 q2 q3, relabel (xyzQubitMap H1 H2 H3)
        ((xyzCL H1 H2 H3).hKeep (Sum.inr (c1, q2)) q3) =
      xyzStab H1 H2 H3 (.inl (c1, q2, q3))) ∧
    Submodule.map (relabelL (xyzQubitMap H1 H2 H3)) (xyzCL H1 H2 H3).group =
      Submodule.span (ZMod 2) (Set.range (xyzStab H1 H2 H3)) := by sorry

end CoupledLayerCodes
