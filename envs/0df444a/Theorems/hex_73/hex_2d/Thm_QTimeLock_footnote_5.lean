-- Prove2me | Theorems.hex_73.hex_2d.Thm_QTimeLock_footnote_5
-- name    : QTimeLock.footnote_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:27.917798+00:00
-- url     : https://prove2.me/theorems/732d2b27-b910-53b3-b01a-3267e1b1194b
-- title:
--   Footnote 5 — $2^k\sin^2\theta\le1$, so $|\mathrm{Init}\rangle$ is well defined
-- statement:
--   For the parameters of Construction 3.1, namely $k=2\lfloor\log_2(T+1)\rfloor-2$, $g=\lceil T/2\rceil-1$ and $\theta=\pi/(4g+2)$,
--   $$2^k\sin^2\theta\ \le\ 1 .$$
--   Hence the amplitude $\sqrt{1-2^k\sin^2\theta}$ of $|\bot\rangle$ in Equation (4) is a real number, and the solver's initial state $|\mathrm{Init}\rangle$ is a unit vector. Equality holds for $T\in\{1,2,3,4\}$.
--
--   Differences from the source:
--   - encoding: k(T) = 2⌊log₂(T+1)⌋ − 2 and g = ⌈T/2⌉ − 1 (undefined at T = 0, where k = −2) → natural-number truncation, so k(0) = 0 = k(1) and g(0) = 0 = g(1): T = 0 is treated as T = 1; reason: only the undefined case T = 0 is affected; all T ≥ 1 are unchanged
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 12, footnote 5

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false

namespace QTimeLock

/-- **Footnote 5** (arXiv:2609.38894v1, p. 12). For the parameters of Construction 3.1,
`k = 2⌊log₂(T + 1)⌋ − 2`, `g = ⌈T/2⌉ − 1` and `θ = π/(4g + 2)`, one has `2^k sin²θ ≤ 1`, so the state
`|Init⟩` of Equation (4) is well defined. -/
theorem footnote_5 (T : ℕ) : (2 : ℝ) ^ kOf T * Real.sin (thetaOf T) ^ 2 ≤ 1 := by sorry

end QTimeLock
