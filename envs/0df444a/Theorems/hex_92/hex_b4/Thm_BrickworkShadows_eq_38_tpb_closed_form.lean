-- Prove2me | Theorems.hex_92.hex_b4.Thm_BrickworkShadows_eq_38_tpb_closed_form
-- name    : BrickworkShadows.eq_38_tpb_closed_form
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:43:15.302731+00:00
-- url     : https://prove2.me/theorems/92b49230-1391-54f4-9b49-3f534398be08
-- title:
--   Eq. (38) — closed form $t_{pb}(n)=6^{n/2}((\sqrt{41}+5)^{n/2}+(-1)^{n/2}(\sqrt{41}-5)^{n/2})$ and $t_{pb}(n)/(10\sqrt3)^n=\Sigma_{pb}(n)$
-- statement:
--   For every even $n=2M\ge2$, $t_{pb}(n)=6^{n/2}\big((\sqrt{41}+5)^{n/2}+(-1)^{n/2}(\sqrt{41}-5)^{n/2}\big)$, and hence $t_{pb}(n)/(10\sqrt3)^n=\Sigma_{pb}(n)$ (inserting (38) into (14) shows (10)).
--
--   Differences from the source:
--   - encoding: t_pb(n), n even → tPB M with n = 2M, [NeZero M]; complex trace equated to the real closed form; reason: Lean convention; same values
-- source:
--   arXiv:2211.09835v2, Eq. (38), p. 10

import Mathlib
import Definitions.hex_30.hex_5b.Def_BrickworkShadows_TwoCopyTraces
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms

namespace BrickworkShadows

/-- arXiv:2211.09835v2, Eq. (38), p. 10: for every even `n = 2M ≥ 2`,
`t_pb(n) = 6^{n/2}((√41 + 5)^{n/2} + (−1)^{n/2}(√41 − 5)^{n/2})`, and hence (inserting into
Eq. (14)) `t_pb(n)/(10√3)^n = Σ_pb(n)`. -/
theorem eq_38_tpb_closed_form (M : ℕ) [NeZero M] :
    tPB M = (((6 : ℝ) ^ M * ((Real.sqrt 41 + 5) ^ M + (-1) ^ M * (Real.sqrt 41 - 5) ^ M) : ℝ) : ℂ) ∧
    tPB M / (((10 * Real.sqrt 3 : ℝ) : ℂ)) ^ (2 * M) = (sigmaPB (2 * M) : ℂ) := by sorry

end BrickworkShadows
