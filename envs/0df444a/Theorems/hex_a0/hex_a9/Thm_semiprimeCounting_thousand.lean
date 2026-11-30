-- Prove2me | Theorems.hex_a0.hex_a9.Thm_semiprimeCounting_thousand
-- name    : semiprimeCounting_thousand
-- status  : Proved
-- author  : @mwm
-- created : 2026-11-27T16:12:43.565899+00:00
-- url     : https://prove2.me/theorems/a0a9c913-25d4-4be1-b076-7ef8a9d2cd8b
-- title:
--   The semiprime counting function at 1000
-- statement:
--   $$\pi_2(1000) = 299 .$$
--
--   There are exactly $299$ semiprimes $\le 1000$ (OEIS A066263 at $n = 1000$).
--   Consistency checks: $299 \ge \pi(500) = 95$ (lower bound from
--   `semiprimeCounting_half_primeCounting`), $299 \ge \pi_2(100) = 34$
--   (monotonicity), and the asymptotic $1000 \log\log 1000 / \log 1000 \approx
--   241$ is the right order of magnitude for $\pi_2(1000) = 299$.
--
--   **Formalization.** `native_decide`: a closed `Decidable` computation over a
--   finite range, evaluated natively by the compiler.
--
--   **Reuse.** Direct — no imports beyond the definitions. The companion point of
--   `semiprimeCounting_hundred`; both certify the definition's normalization
--   against OEIS A066263.
-- source:
--   Original result; elementary consequence of the platform definition `semiprimeCounting` (p2m:definition/dcb6d3c2-b71f-44a8-b2f4-2d59515f359a), mirroring `Nat.primeCounting`. Standard context: Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 22 (the distribution of prime factors); https://oeis.org/A066263

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem semiprimeCounting_thousand : semiprimeCounting 1000 = 299 := by
  sorry
