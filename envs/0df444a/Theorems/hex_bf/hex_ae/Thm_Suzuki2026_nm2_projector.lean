-- Prove2me | Theorems.hex_bf.hex_ae.Thm_Suzuki2026_nm2_projector
-- name    : Suzuki2026.nm2_projector
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:02:32.374118+00:00
-- url     : https://prove2.me/theorems/bfaed31b-7d78-5c86-b619-6ad22fede3d3
-- title:
--   $(n,n-2)$ code: $P_\theta$ is a Hermitian projector
-- statement:
--   For $n\ge1$ and angles with $\sum_ie^{2i\theta_i}=0$: $L_1^2=I$, $Q_2^2=I$, $L_1Q_2=Q_2L_1$, $P_\theta^2=P_\theta$ and $P_\theta$ is Hermitian.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Appendix (construction of the $(n,n-2)$ strategies)

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem nm2_projector {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : AngleCond θ) :
    L1 θ * L1 θ = 1 ∧ Q2 θ * Q2 θ = 1 ∧ L1 θ * Q2 θ = Q2 θ * L1 θ ∧
      Ptheta θ * Ptheta θ = Ptheta θ ∧ (Ptheta θ).IsHermitian := by sorry

end Suzuki2026
