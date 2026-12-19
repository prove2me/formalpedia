-- Prove2me | Theorems.hex_6d.hex_7d.Thm_ConstructiveBundling_proposition_11
-- name    : ConstructiveBundling.proposition_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:24.628758+00:00
-- url     : https://prove2.me/theorems/6d7d41cb-ecf7-551c-a40a-fe75b54e51bc
-- title:
--   Proposition 11 — solvability of the sandwich-and-chord inequalities
-- statement:
--   For real $a, b, c, d$ there exist $x, y$ with $x > y$, $ax > b$, $cx > d$, $ay < b$, $cy < d$, $ad \ge bc$ if and only if (1) $a, b, c, d > 0$ and $ad \ge bc$; or (2) $a, c > 0$, $b, d < 0$ and $ad \ge bc$; or (3) $a, c > 0$, $b \le 0$, $d \ge 0$.
--
--   Differences from the source:
--   - encoding: "the above inequalities" (displayed before the proposition on the same page) → the six inequalities written out in the statement; reason: the statement refers to the display; same inequalities
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Proposition 11, OA p. 16, PDF p. 62

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

/-- **Proposition 11** (arXiv:2502.07863v4, Proposition 11, OA p. 16). For real numbers `a, b, c, d`, there
exist `x` and `y` satisfying `x > y`, `ax > b`, `cx > d`, `ay < b`, `cy < d`, `ad ≥ bc` if and only if one
of the following holds: (1) `a, b, c, d > 0` and `ad ≥ bc`; (2) `a, c > 0`, `b, d < 0` and `ad ≥ bc`;
(3) `a, c > 0`, `b ≤ 0` and `d ≥ 0`. -/
theorem proposition_11 (a b c d : ℝ) :
    (∃ x y : ℝ, y < x ∧ b < a * x ∧ d < c * x ∧ a * y < b ∧ c * y < d ∧ b * c ≤ a * d) ↔
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ b * c ≤ a * d) ∨
        (0 < a ∧ 0 < c ∧ b < 0 ∧ d < 0 ∧ b * c ≤ a * d) ∨
        (0 < a ∧ 0 < c ∧ b ≤ 0 ∧ 0 ≤ d) := by sorry

end ConstructiveBundling
