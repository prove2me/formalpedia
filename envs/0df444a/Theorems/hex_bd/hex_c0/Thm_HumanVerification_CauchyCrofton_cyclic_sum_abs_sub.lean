-- Prove2me | Theorems.hex_bd.hex_c0.Thm_HumanVerification_CauchyCrofton_cyclic_sum_abs_sub
-- name    : HumanVerification.CauchyCrofton.cyclic_sum_abs_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:35:10.430713+00:00
-- url     : https://prove2.me/theorems/bdc00221-7467-543a-908b-70331cda9d64
-- title:
--   Cauchy Crofton: cyclic sum abs sub
-- statement:
--   **Cyclic total variation of a unimodal sequence.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicSum.lean#L23-L223
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/CyclicSum.lean#L23-L223

import Mathlib
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
set_option autoImplicit true
open MeasureTheory Set
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.cyclic_sum_abs_sub {m : ℕ} (hm : 0 < m) (a : ℤ → ℝ)
    (hper : ∀ j : ℤ, a (j + m) = a j)
    (hcross : ∀ t : ℝ, t ≠ 0 → ∀ j k : ℤ, a j ≤ t → t < a (j + 1) → a k ≤ t → t < a (k + 1) →
      ∃ q : ℤ, k = j + q * m)
    {M N : ℝ} (hMle : ∀ j : ℤ, a j ≤ M) (hMex : ∃ j : ℤ, a j = M)
    (hNle : ∀ j : ℤ, N ≤ a j) (hNex : ∃ j : ℤ, a j = N) :
    ∑ j ∈ Finset.range m, |a ((j : ℤ) + 1) - a (j : ℤ)| = 2 * (M - N) := by sorry
