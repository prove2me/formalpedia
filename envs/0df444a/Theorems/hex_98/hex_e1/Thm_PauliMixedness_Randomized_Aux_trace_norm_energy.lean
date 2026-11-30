-- Prove2me | Theorems.hex_98.hex_e1.Thm_PauliMixedness_Randomized_Aux_trace_norm_energy
-- name    : PauliMixedness.Randomized.Aux.trace_norm_energy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:53:35.062019+00:00
-- url     : https://prove2.me/theorems/98e164f4-d1e0-5af2-8c1a-ae881c1d4bc0
-- title:
--   $\|\rho-\rho_{\rm mm}\|_1^2\le L$
-- statement:
--   For every density matrix $\rho$ on $N$ qubits, with $L=\sum_{Q\ne I}\alpha_Q^2$ and $\alpha_Q=\operatorname{Re}\operatorname{Tr}(Q\rho)$,
--
--   $$\|\rho-\rho_{\rm mm}\|_1^2\le L\qquad\text{and}\qquad\|\rho-\rho_{\rm mm}\|_1\le2,$$
--
--   where $\|\cdot\|_1$ is the (unhalved) trace norm. The first inequality is the $\ell_1$–$\ell_2$ comparison of §2.1 combined with Parseval for the Pauli basis.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, §2.1 p.5 and proof of Theorem 1.1 p.17

import Definitions.hex_de.hex_e0.Def_PauliMixedness_Randomized_QuantumModel

namespace PauliMixedness.Randomized.Aux

/-- §2.1 p.5 / §3.4: ‖ρ-ρ_mm‖₁² ≤ Σ_{Q≠I} α_Q² = L, and ‖ρ-ρ_mm‖₁ ≤ 2. -/
theorem trace_norm_energy (N : ℕ) (ρ : Operator N) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    QAlgorithms.traceNorm (ρ - maximallyMixed N) ^ 2 ≤ totalPauliEnergy ρ ∧
    QAlgorithms.traceNorm (ρ - maximallyMixed N) ≤ 2 := by sorry

end PauliMixedness.Randomized.Aux
