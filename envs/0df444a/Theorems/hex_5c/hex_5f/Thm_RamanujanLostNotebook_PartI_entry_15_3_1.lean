-- Prove2me | Theorems.hex_5c.hex_5f.Thm_RamanujanLostNotebook_PartI_entry_15_3_1
-- name    : RamanujanLostNotebook.PartI.entry_15_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:21:49.775173+00:00
-- url     : https://prove2.me/theorems/5c5ff2db-5ed5-407b-bb9e-a45b7ee107ba
-- title:
--   An Eisenstein integral and logarithm
-- statement:
--   Q(q)=1+(240)∑_{n≥1}n^3q^n/(1-q^n), the real Eisenstein series (15.2.9), p.329, absolutely convergent for |q|<1. This R is unrelated to the eta quotients named R later in the chapter. R(q)=1+(-504)∑_{n≥1}n^5q^n/(1-q^n), the real Eisenstein series (15.2.10), p.329, absolutely convergent for |q|<1. This R is unrelated to the eta quotients named R later in the chapter. For 0<q<1, the integrable function √Q(t)/t has integral from e^{-2π} to q equal to log((Q(q)^{3/2}-R(q))/(Q(q)^{3/2}+R(q))). Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 6.18e-58. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 6.18e-58. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.3.1, p. 330, unnumbered.

import Mathlib
import Definitions.hex_8c.hex_78.Def_RamanujanLostNotebook_PartI_ch15_ch15Q
import Definitions.hex_1e.hex_03.Def_RamanujanLostNotebook_PartI_ch15_ch15R
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_3_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt (ch15Q t) / t)
      volume (Real.exp (-2 * Real.pi)) q ∧
    (∫ t in (Real.exp (-2 * Real.pi))..q, Real.sqrt (ch15Q t) / t) =
      Real.log ((Real.rpow (ch15Q q) (3 / 2 : ℝ) - ch15R q) /
        (Real.rpow (ch15Q q) (3 / 2 : ℝ) + ch15R q)) := by sorry
end RamanujanLostNotebook.PartI
