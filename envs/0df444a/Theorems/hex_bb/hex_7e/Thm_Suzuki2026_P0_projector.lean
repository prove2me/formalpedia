-- Prove2me | Theorems.hex_bb.hex_7e.Thm_Suzuki2026_P0_projector
-- name    : Suzuki2026.P0_projector
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:59:24.200857+00:00
-- url     : https://prove2.me/theorems/bb7e7fac-f909-5498-b636-01ac65c9bcbc
-- title:
--   $J^2=I$ and $P_0$ is a Hermitian projector of trace $2^{n-1}$
-- statement:
--   For $n\ge1$: $J^2=I$, $P_0^2=P_0$, $P_0$ is Hermitian, and $\operatorname{Tr}P_0=2^{n-1}$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.3, definition of $J$ and $P_0$

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem P0_projector {n : ℕ} (hn : 1 ≤ n) :
    J n * J n = 1 ∧ P0 n * P0 n = P0 n ∧ (P0 n).IsHermitian ∧ (P0 n).trace = (2 : ℂ) ^ (n - 1) := by sorry

end Suzuki2026
