-- Prove2me | Theorems.hex_80.hex_69.Thm_RamanujanLostNotebook_PartI_entry_16_1_1
-- name    : RamanujanLostNotebook.PartI.entry_16_1_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:26:28.011796+00:00
-- url     : https://prove2.me/theorems/8069e83d-6293-4fb8-94a4-08d6430fe2bb
-- title:
--   Gaussian integral of one growing q-product
-- statement:
--   Let a be complex, m,k real, k nonzero, |a|<1 and |a| exp(2mk-k^2)<1. Put q=exp(-2k^2), with (z;q)_infinity=product over j>=0 of (1-z q^j) and (q;q)_n=product over j=1,...,n of (1-q^j). The function f(x)=exp(-x^2+2mx)(-aq exp(2kx);q)_infinity is absolutely integrable. The series s_n=exp((m+nk)^2)a^n q^(n(n+1)/2)/(q;q)_n is absolutely summable, all its denominators are nonzero, and the integral of f equals sqrt(pi) times its sum. Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. We also require |a| exp(2mk-k^2)<1, which the printed |a|<1 does not imply; the displayed summand equals exp(m^2)(a exp(2mk-k^2))^n/(q;q)_n, so at a=1/2,m=k=1 it does not tend to zero. This domain repair is ours, not an editorial correction.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we exclude k=0, allowed by the printed real-k hypothesis, because q=exp(-2k^2)=1 is outside the analytic q-product domain. We also require |a| exp(2mk-k^2)<1, which the printed |a|<1 does not imply; the displayed summand equals exp(m^2)(a exp(2mk-k^2))^n/(q;q)_n, so at a=1/2,m=k=1 it does not tend to zero. This domain repair is ours, not an editorial correction.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.1, p. 367, eq. (16.1.3).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_16_1_1 (a : ℂ) (m k : ℝ) (hk : k ≠ 0) (ha : ‖a‖ < 1)
    (hgeom : ‖a‖ * Real.exp (2 * m * k - k ^ 2) < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) * qPochInf (-a * q * (Real.exp (2 * k * x) : ℂ)) q
    let s : ℕ → ℂ := fun n =>
      (Real.exp ((m + (n : ℝ) * k) ^ 2) : ℂ) * a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n
    Integrable f ∧ Summable s ∧ (∀ n : ℕ, qPoch q q n ≠ 0) ∧
      (∫ x : ℝ, f x) = (Real.sqrt Real.pi : ℂ) * ∑' n : ℕ, s n := by sorry
end RamanujanLostNotebook.PartI
