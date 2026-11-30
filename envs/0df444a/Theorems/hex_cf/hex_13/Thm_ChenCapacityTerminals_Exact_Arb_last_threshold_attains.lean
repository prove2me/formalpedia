-- Prove2me | Theorems.hex_cf.hex_13.Thm_ChenCapacityTerminals_Exact_Arb_last_threshold_attains
-- name    : ChenCapacityTerminals.Exact.Arb.last_threshold_attains
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:23:19.499697+00:00
-- url     : https://prove2.me/theorems/cf13b9a9-98a2-5280-863d-eecad92a4906
-- title:
--   Corollary 5.1: a ratio within $1/(2n^2)$ below $\Gamma_f$ attains $\Gamma_f$
-- statement:
--   This is the final step in the proof of Corollary 5.1 (weighted arboricity).
--
--   Let $n\ge 2$. Consider two ratios $a/b$ and $c/d$ with integer numerators $a,c$ and denominators $1\le b,d\le n-1$. Suppose $a/b\le c/d$, and suppose the first ratio exceeds the threshold $c/d-1/(2n^2)$:
--   $$\frac cd-\frac1{2n^2}<\frac ab\le\frac cd .$$
--   Then the two ratios are equal:
--   $$\frac ab=\frac cd .$$
--
--   In the paper, $c/d$ is the fractional arboricity
--   $$\Gamma_f=\max_{|U|\ge 2}\frac{c(E[U])}{|U|-1},$$
--   and $a/b$ is the ratio of the set returned by one last threshold test at $q=\Gamma_f-1/(2n^2)$. Every such ratio has denominator at most $n-1$, so the returned set attains $\Gamma_f$ exactly, "because any two distinct such ratios differ by at least $1/(n-1)^2$".
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1, last paragraph: 'one last threshold test at q = Γf − 1/(2n²) returns a set with ratio greater than q. It attains Γf because any two distinct such ratios differ by at least 1/(n − 1)²'.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

theorem last_threshold_attains (n : ℕ) (hn : 2 ≤ n) (a c : ℤ) (b d : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n - 1)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1) (hle : (a : ℝ) / b ≤ (c : ℝ) / d)
    (hgt : (c : ℝ) / d - 1 / (2 * (n : ℝ) ^ 2) < (a : ℝ) / b) :
    (a : ℝ) / b = (c : ℝ) / d := by sorry

end ChenCapacityTerminals.Exact.Arb
