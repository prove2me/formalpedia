-- Prove2me | Theorems.hex_4f.hex_04.Thm_LocalLindbladLearn_eq_22
-- name    : LocalLindbladLearn.eq_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:26.557933+00:00
-- url     : https://prove2.me/theorems/4f04591b-71e7-5845-b938-2b14823dd7a4
-- title:
--   Local Walsh–Hadamard inversion (Eq. (22))
-- statement:
--   Let $\Phi$ be any linear map on $n$-qubit operators, with $\chi$-matrix $\chi$ (the published `chiCoeff`) and PTM generator entries $L_{vw}=2^{-n}\operatorname{tr}(P_v\Phi(P_w))$. For every qubit set $S$, every shift $u$ supported on $S$ and every label $b\in\mathbb F_2^{2S}$, the local extension sum satisfies
--   $$\chi^S_{b,b\oplus u}:=\sum_{b':\,b'|_S=b}\chi_{b',b'\oplus u}=\frac{1}{\xi_{b,b\oplus u}\,4^{|S|}}\sum_{w\in\mathbb F_2^{2S}}\xi^{-1}_{w\oplus u,w}\,L_{w\oplus u,w}\,(-1)^{\langle b,w\rangle_s}.$$
--   Moreover the local Hadamard matrix $H_S$ with entries $(-1)^{\langle b,w\rangle_s}$ satisfies
--   $$H_S^{\top}H_S=4^{|S|}I .$$
--
--   The inversion has condition number one, so errors in the PTM entries pass to the local extension sums without amplification.
--
--   Differences from the source:
--   - generalization: a qubit set $S$ with $|S|\le k$ (p. 28) → every qubit set $S$; reason: the identity and the orthogonality hold for every $S$; the case $|S|\le k$ is a special case
--   - encoding: $H_S^\top H_S=4^{|S|}I$ → integer matrices indexed by the labels supported in $S$; reason: same matrix
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Eq. (22), p. 29 (PDF 31), with the context on p. 28 (PDF 30)

import Mathlib
import Definitions.hex_67.hex_13.Def_LocalLindbladLearn_ChiMatrix
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn

namespace LocalLindbladLearn

/-- Eq. (22) (local Walsh–Hadamard inversion, p. 29, PDF 31), arXiv:2606.20535v3: for every linear
map `Φ` on `n`-qubit operators, every qubit set `S`, every shift `u` and every label `b` supported
on `S`, the local extension sum is
`χ^S_{b,b⊕u} = (1/(ξ_{b,b⊕u} 4^{|S|})) Σ_{w ∈ 𝔽₂^{2S}} ξ_{w⊕u,w}^{−1} L_{w⊕u,w} (−1)^{⟨b,w⟩_s}`
with `L_vw = 2^{−n} tr(P_v Φ(P_w))`; and the local Hadamard matrix satisfies
`H_Sᵀ H_S = 4^{|S|} I`. -/
theorem eq_22 {n : ℕ} (Φ : Super (Qubits n) (Qubits n)) :
    (∀ (S : Finset (Fin n)) (u b : Pauli n), support u ⊆ S → support b ⊆ S →
        localExtSum (chiCoeff Φ) S u b = eq22Inv (ptmC Φ) S u b) ∧
      ∀ S : Finset (Fin n), (hadamardS S)ᵀ * hadamardS S = ((4 : ℤ) ^ S.card) • 1 := by sorry

end LocalLindbladLearn
