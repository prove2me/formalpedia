-- Prove2me | Theorems.hex_d8.hex_9d.Thm_ProperEqExtensive_PPADRed_ratRound_spec
-- name    : ProperEqExtensive.PPADRed.ratRound_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:17.03599+00:00
-- url     : https://prove2.me/theorems/d89d665f-eeff-56de-8d2a-f3c5a6901eed
-- title:
--   Rational rounding recovers fractions with bounded denominator
-- statement:
--   Let $r\in\mathbb Q$, $H\in\mathbb N$, and let $b\in\mathbb Q$ have reduced denominator at most $H$. If
--
--   $$|b - r| < \frac{1}{2H^2},$$
--
--   then rational rounding recovers $b$ exactly: $\operatorname{ratRound}(r,H) = b$. Here $\operatorname{ratRound}(r,H)$ is the continued-fraction convergent of $r$ with denominator at most $H$ that is closest to $r$.
--
--   This is the correctness statement for rational reconstruction. An exact rational point with known denominator bound $H$ can be computed from any rational approximation that is accurate to within $1/(2H^2)$ in each coordinate.
-- source:
--   Legendre's theorem on rational approximation (cf. Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization, Sec. 5.1). Used for arXiv:2602.10096v1, proof of Theorem 5.7 (2) (PPAD membership).

import Mathlib
import Definitions.hex_df.hex_f7.Def_ProperEqExtensive_PPADRed_RatRound

namespace ProperEqExtensive.PPADRed

theorem ratRound_spec (r : ℚ) (H : ℕ) (b : ℚ) (hb : b.den ≤ H) (hbr : |(b : ℝ) - r| < 1 / (2 * (H : ℝ) ^ 2)) : ratRound r H = b := by sorry

end ProperEqExtensive.PPADRed
