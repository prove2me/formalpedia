-- Prove2me | Theorems.hex_9b.hex_42.Thm_LogPi_ln_pi_transcendental
-- name    : LogPi.ln_pi_transcendental
-- status  : Open
-- author  : @LG
-- created : 2026-12-10T19:24:02.65188+00:00
-- url     : https://prove2.me/theorems/9b426ea8-cef7-5272-922f-327340dc36c4
-- title:
--   Stronger target — ln π is transcendental
-- statement:
--   The stronger conjecture that $\ln\pi$ is transcendental over $\mathbb{Q}$. This implies irrationality and is implied by Schanuel's conjecture; it is open unconditionally.
-- source:
--   https://en.wikipedia.org/wiki/Schanuel%27s_conjecture

import Mathlib

namespace LogPi
theorem ln_pi_transcendental : Transcendental ℚ (Real.log Real.pi) := by sorry
end LogPi
