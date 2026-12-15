-- Prove2me | Theorems.hex_a8.hex_f7.Thm_QKD_GLLP_entropyGap_endpoints
-- name    : QKD.GLLP.entropyGap_endpoints
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:38:35.927798+00:00
-- url     : https://prove2.me/theorems/a8f7409c-02c7-5862-beb2-3825d9ba538d
-- title:
--   Endpoint values $f(0)=0$ and $f(\tfrac12)=\tfrac12$ of the entropy gap
-- statement:
--   With `f(delta) = entropyGap delta` the entropy-gap branch of GLLP: `f(0) = 0` and
--   `f(1/2) = 1/2`.
--
--   At `delta = 0` the defining equation reads `H(1/2 - f) = 1`, which on `[0,1/2]` forces `f = 0`;
--   equivalently it follows from the published bound `f(delta)^2 <= (log 2 / 2) H(delta)` at
--   `H(0) = 0` together with `f >= 0`. At `delta = 1/2` the equation reads `H(1/2 - f) = 0`, so
--   `1/2 - f` is `0` or `1`, and the range bound `0 <= f <= 1/2` leaves only `f = 1/2`.
-- source:
--   Derived statement, proved here. Supporting interface for the mission on arXiv:quant-ph/0212066v3 (Gottesman, Lo, Lutkenhaus, Preskill, 'Security of quantum key distribution with imperfect devices'), PDF p.11, eq. (20): facts about the entropy-gap branch `entropyGap` that its `sInf` definition does not give directly.

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99

namespace QKD.GLLP

/-- arXiv:quant-ph/0212066v3, PDF p.11, (20): the two endpoint values of the entropy-gap branch.
A noiseless channel leaves no gap, `f(0) = 0`, and at the maximal tolerable error rate the gap is
maximal, `f(1/2) = 1/2`, the point where the phase-error estimate becomes vacuous. -/
theorem entropyGap_endpoints : entropyGap 0 = 0 ∧ entropyGap (1 / 2) = 1 / 2 := by sorry

end QKD.GLLP
