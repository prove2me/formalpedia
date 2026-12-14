-- Prove2me | Theorems.hex_65.hex_4c.Thm_RamanujanLostNotebook_PartI_entry_6_8_2
-- name    : RamanujanLostNotebook.PartI.entry_6_8_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:32.212984+00:00
-- url     : https://prove2.me/theorems/654c1836-7e8f-47da-b8a7-5a13b9e95668
-- title:
--   Corrected elementary periodic fraction
-- statement:
--   Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. Let μ_n=√(a²+4)/(((a+√(a²+4))/2)^n−((a−√(a²+4))/2)^n). For real a,b,c>0 and n≥1, the periodic fraction consisting of n successive 1/a fractions followed by b/c converges to (−c+(1−b)μ_{n+1}/μ_n+√((c+(1+b)μ_{n+1}/μ_n)²+4b(−1)^nμ_{n+1}²))/2. Exact assumptions: 0 < a; 0 < b; 0 < c; 0 < n. Differs from the printed source: This is Andrews–Berndt’s corrected replacement for the false (6.8.2) of Entry 6.8.1. We retain their positive-real assumptions and make the implicit n≥1 requirement explicit so μ_n is defined. Independent pre-compile audit: The corrected periodic expression agrees at three parameter tuples; residual ≤ 9.15e-111.
--
--   **Discrepancy from the printed source.** This is Andrews–Berndt’s corrected replacement for the false (6.8.2) of Entry 6.8.1. We retain their positive-real assumptions and make the implicit n≥1 requirement explicit so μ_n is defined. Independent pre-compile audit: The corrected periodic expression agrees at three parameter tuples; residual ≤ 9.15e-111.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.8.2, p. 174, eq. (6.8.3)–(6.8.4).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_2a.hex_a6.Def_RamanujanLostNotebook_PartI_ch06_ch6Mu
import Definitions.hex_c4.hex_89.Def_RamanujanLostNotebook_PartI_ch06_ch6PeriodicDen
import Definitions.hex_42.hex_9d.Def_RamanujanLostNotebook_PartI_ch06_ch6PeriodicNum

namespace RamanujanLostNotebook.PartI
theorem entry_6_8_2 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    ch6HasCF false 1 (ch6PeriodicNum b n) (ch6PeriodicDen a c n)
      (((-c + (1 - b) * ch6Mu a (n + 1) / ch6Mu a n +
        Real.sqrt ((c + (1 + b) * ch6Mu a (n + 1) / ch6Mu a n) ^ 2 +
          4 * b * (-1 : ℝ) ^ n * ch6Mu a (n + 1) ^ 2)) / 2 : ℝ) : ℂ) := by sorry
end RamanujanLostNotebook.PartI
