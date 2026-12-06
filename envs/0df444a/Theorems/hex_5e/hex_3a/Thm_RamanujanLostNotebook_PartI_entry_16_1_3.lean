-- Prove2me | Theorems.hex_5e.hex_3a.Thm_RamanujanLostNotebook_PartI_entry_16_1_3
-- name    : RamanujanLostNotebook.PartI.entry_16_1_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:26:20.745397+00:00
-- url     : https://prove2.me/theorems/5e3af85c-add3-4e80-815a-2a3309b8e69b
-- title:
--   Fourier Gaussian integral of a reciprocal q-product
-- statement:
--   Let a be complex, m,k real, k nonzero and |a|<1. Put q=exp(-2k^2), with (z;q)_infinity=product over j>=0 of (1-z q^j) and (q;q)_n=product over j=1,...,n of (1-q^j). The function f(x)=exp(-x^2+2mx)/(a exp(2ikx);q)_infinity is absolutely integrable, its denominator is nonzero at every real x, and its integral equals sqrt(pi) exp(m^2)(-a exp(-k^2+2imk);q)_infinity. Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. The formula itself is unchanged; absolute integrability and pointwise denominator nonvanishing are conclusions. This exclusion is ours, not an editorial correction.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. The formula itself is unchanged; absolute integrability and pointwise denominator nonvanishing are conclusions. This exclusion is ours, not an editorial correction.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.3, p. 368, eq. (16.1.5).

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_16_1_3 (a : ℂ) (m k : ℝ) (hk : k ≠ 0) (ha : ‖a‖ < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) / qPochInf (a * Complex.exp (2 * Complex.I * (k : ℂ) * (x : ℂ))) q
    Integrable f ∧ (∀ x : ℝ, qPochInf (a * Complex.exp (2 * Complex.I * (k : ℂ) * (x : ℂ))) q ≠ 0) ∧
      (∫ x : ℝ, f x) =
        (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) * qPochInf (-a * Complex.exp (-((k : ℂ) ^ 2) + 2 * Complex.I * (m : ℂ) * (k : ℂ))) q := by sorry
end RamanujanLostNotebook.PartI
