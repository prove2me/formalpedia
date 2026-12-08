-- Prove2me | Theorems.hex_68.hex_af.Thm_Sabau2026_modes_invertible
-- name    : Sabau2026.modes_invertible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:29:43.627189+00:00
-- url     : https://prove2.me/theorems/68af7c11-7100-5c58-a7bb-23d626cfd9fc
-- title:
--   Proof of Theorem 1: every mode matrix $A_\sigma$ is invertible
-- statement:
--   For every $\sigma\in\{0,1\}^3$, $A_\sigma=-I+\mathrm{diag}(\sigma)W$ is invertible.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Proof of Theorem 1, exact flow formula

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

theorem modes_invertible (σ : Fin 3 → Bool) : (-1 + diagOf σ * W0).det ≠ 0 := by sorry

end Sabau2026
