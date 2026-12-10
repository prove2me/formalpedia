-- Prove2me | Theorems.hex_a2.hex_3e.Thm_EisertEntQIT_QuantumGames_example_6_4
-- name    : EisertEntQIT.QuantumGames.example_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:09:29.276484+00:00
-- url     : https://prove2.me/theorems/a23ec1b4-73e8-5062-86a0-57ab5c7d2275
-- title:
--   Example 6.4 — Alice's strategy $M=U(\pi/2,\pi/2)$ guarantees pay-off 3 against every classical mixed strategy of Bob
-- statement:
--   In the quantum Prisoners' Dilemma with initial state $\psi_{CC}$, Alice's strategy $M=\frac1{\sqrt2}\begin{pmatrix}i&1\\-1&-i\end{pmatrix}$ (6.54) equals $U(\pi/2,\pi/2)$ (so $\phi_A=\theta_A=\pi/2$) and lies in $S^{(6.2)}$, and $P_A(M,\mathcal E_B)=3$ for every classical mixed strategy $\mathcal E_B=p_BC+(1-p_B)D$ of Bob, $p_B\in[0,1]$.
--
--   Differences from the source:
--   - encoding: a quantum strategy E ≃ U, measurement projectors π_xy built from the vectors (6.12)-(6.15) → the strategy is its 2×2 matrix U; π_xy = |ψ_xy⟩⟨ψ_xy| with ψ_xy = (X_x ⊗ X_y)ψ_CC, X_C = C, X_D = D; reason: the pay-offs depend only on (U ⊗ V)ρ(U ⊗ V)†, and (X_x ⊗ X_y)ψ_CC equals (6.12)-(6.15) up to a sign, so the projectors are the source's
--   - encoding: Bob implements C and D with probabilities p_B and 1 − p_B → the pay-off of the final state p_B (M ⊗ C)ρ(M ⊗ C)† + (1 − p_B)(M ⊗ D)ρ(M ⊗ D)†; reason: the final state of a mixed strategy (6.38); no instance changes
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 6.4, p. 115

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame

namespace EisertEntQIT.QuantumGames

/-- **Example 6.4** (Eisert, arXiv:quant-ph/0610253v1, pp. 115-116). In the quantum Prisoners'
Dilemma with initial state `ψ_CC`, Alice's strategy `M = (1/√2)[[i, 1], [−1, −i]]` (6.54) is
`U(π/2, π/2) ∈ S^(6.2)` (`φ_A = θ_A = π/2`), and it guarantees her `P_A(M, E_B) = 3` against every
classical mixed strategy `E_B = p_B C + (1 − p_B) D` of Bob, `p_B ∈ [0, 1]`. -/
theorem example_6_4 :
    opM = twoParam (Real.pi / 2) (Real.pi / 2) ∧ opM ∈ S62 ∧
    ∀ pB ∈ Set.Icc (0 : ℝ) 1, payoffVsClassicalMix psiCC pdTableA opM pB = 3 := by sorry

end EisertEntQIT.QuantumGames
