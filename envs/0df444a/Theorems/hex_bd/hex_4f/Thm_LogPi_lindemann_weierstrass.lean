-- Prove2me | Theorems.hex_bd.hex_4f.Thm_LogPi_lindemann_weierstrass
-- name    : LogPi.lindemann_weierstrass
-- status  : Proved
-- author  : @LG
-- created : 2026-12-10T19:23:51.360221+00:00
-- url     : https://prove2.me/theorems/bd4fa9e0-c0fe-5669-b2bc-d25b2c84afa2
-- title:
--   Lindemann–Weierstrass — e^α transcendental for nonzero algebraic α
-- statement:
--   The Hermite–Lindemann form of the Lindemann–Weierstrass theorem: for every nonzero complex algebraic number $\alpha$ (over $\mathbb{Q}$), $e^\alpha$ is transcendental over $\mathbb{Q}$. This is the result that yields the transcendence of $\pi$ (take $\alpha=i\pi$) and of $e$ (take $\alpha=1$).
-- source:
--   https://en.wikipedia.org/wiki/Lindemann%E2%80%93Weierstrass_theorem

import Mathlib

namespace LogPi
theorem lindemann_weierstrass : ∀ α : ℂ, IsAlgebraic ℚ α → α ≠ 0 → Transcendental ℚ (Complex.exp α) := by sorry
end LogPi
