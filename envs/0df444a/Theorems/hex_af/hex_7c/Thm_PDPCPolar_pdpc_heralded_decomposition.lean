-- Prove2me | Theorems.hex_af.hex_7c.Thm_PDPCPolar_pdpc_heralded_decomposition
-- name    : PDPCPolar.pdpc_heralded_decomposition
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:11.745663+00:00
-- url     : https://prove2.me/theorems/af7cd326-1c6c-5cb8-9bf5-4677a4350ab7
-- title:
--   PDPC property 2, Eq. (8): $Z^x\sigma_{AB}Z^{-x}=Z^xU^{\prime*}(\sum_yq_y|\theta_y\rangle\langle\theta_y|\otimes|y\rangle\langle y|)U^\prime Z^{-x}$
-- statement:
--   Let $N$ be a PDPC channel (7), $p$ a probability vector, $|\chi\rangle=\sum_k\sqrt{p_k}|k\rangle|k\rangle$ and $\sigma_{AB}=N_B[\chi_{AB}]$. Let $U'_{AB}:|x\rangle_A|y\rangle_B\mapsto|x\rangle_A|x-y\rangle_B$, $q_y=\sum_kp_k|\alpha_{k,y}|^2$ and, for $q_y\ne0$, $|\theta_y\rangle=q_y^{-1/2}\sum_k\sqrt{p_k}\alpha_{k,y}|k\rangle$. Then each $\theta_y$ with $q_y\neq0$ is a pure state (unit vector), and for every $x\in\mathbb F_d$
--   $$Z^x_A\sigma_{AB}Z^{-x}_A=Z^x_AU'^{*}_{AB}\Big(\sum_{y\in\mathbb F_d}q_y|\theta_y\rangle\langle\theta_y|_A\otimes|y\rangle\langle y|_B\Big)U'_{AB}Z^{-x}_A,$$
--   where the terms with $q_y=0$ are $0$.
--
--   Differences from the source:
--   - reading: θ_y defined only for q_y ≠ 0 while (8) sums over all y ∈ F_d → terms with q_y = 0 are 0 (theta = 0 there by Lean's 0⁻¹ = 0, so q_y |θ_y⟩⟨θ_y| = 0); reason: q_y = 0 forces √p_k α_{k,y} = 0 for every k, so these terms contribute nothing to σ_AB; the identity (9)-(10) holds with them omitted
--   - reading: "define pure states |θ_y⟩" → conjunct: q_y ≠ 0 → θ_y is a unit vector; reason: the sentence asserts that θ_y is a pure state; stated explicitly
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, PDPC property 2: heralded pure-state decomposition, Eq. (8), p. 5

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder Kronecker

namespace PDPCPolar

/-- arXiv:2610.03674v1, Sec. 2.4, second property of PDPC channels, Eq. (8), p. 5.
For a PDPC channel (7) and `|χ⟩ = ∑_k √p_k |k⟩|k⟩`, with `U′_AB : |x⟩_A|y⟩_B ↦ |x⟩_A|x − y⟩_B`,
`q_y = ∑_k p_k |α_{k,y}|²` and, for `q_y ≠ 0`, the pure states
`|θ_y⟩ = q_y^{−1/2} ∑_k √p_k α_{k,y} |k⟩`, the states `σ_AB(x) = Z^x_A σ_AB Z^{−x}_A` satisfy
`σ_AB(x) = Z^x_A U′*_AB (∑_y q_y |θ_y⟩⟨θ_y|_A ⊗ |y⟩⟨y|_B) U′_AB Z^{−x}_A` for every `x ∈ F_d`
(terms with `q_y = 0` are `0`). -/
theorem pdpc_heralded_decomposition (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ)
    (hα : IsPDPC α) (p : ZMod d → ℝ) (hp : IsProbVec p) :
    (∀ y : ZMod d, qWeight α p y ≠ 0 → IsUnitVec (theta α p y)) ∧
    ∀ x : ZMod d, zConjA x (sigmaAB α p) =
      (zPow x ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ)) * (uPrime (d := d))ᴴ * heraldedCore α p *
        uPrime * (zPow (-x) ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by sorry

end PDPCPolar
