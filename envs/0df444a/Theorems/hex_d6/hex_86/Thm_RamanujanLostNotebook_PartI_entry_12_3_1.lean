-- Prove2me | Theorems.hex_d6.hex_86.Thm_RamanujanLostNotebook_PartI_entry_12_3_1
-- name    : RamanujanLostNotebook.PartI.entry_12_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:43.463685+00:00
-- url     : https://prove2.me/theorems/d68603f2-0d1d-4bf8-b704-7e8a07738b79
-- title:
--   Odd-denominator Lambert series for a mock theta series
-- statement:
--   Let q be complex with |q|<1. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); thetaPsi(t)=∑_{k≥0}t^(k(k+1)/2). Assume ∀ n : ℕ, (qPoch (q) ((q ^ 2)) ((n + 1))) ≠ 0; ∀ n : ℕ, (1 - (q ^ ((2 * n) + 1))) ≠ 0; (thetaPsi ((-q))) ≠ 0. Put s0(n)=(((qPoch ((-q)) ((q ^ 2)) (n)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q) ((q ^ 2)) ((n + 1))) ^ 2)) (n∈ℕ); s1(n)=((((-1) ^ n) * (q ^ (((2 * (n ^ 2)) + (3 * n)) + 1))) / (1 - (q ^ ((2 * n) + 1)))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, S0 = (S1 / (thetaPsi ((-q)))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.1, p. 265, eq. (12.3.1).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_1 (q : ℂ) (hq : ‖q‖ < 1)
    (hd0 : ∀ n : ℕ, (qPoch (q) ((q ^ 2)) ((n + 1))) ≠ 0)
    (hd1 : ∀ n : ℕ, (1 - (q ^ ((2 * n) + 1))) ≠ 0)
    (hd2 : (thetaPsi ((-q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-q)) ((q ^ 2)) (n)) * (q ^ ((n + 1) ^ 2))) / ((qPoch (q) ((q ^ 2)) ((n + 1))) ^ 2))
    let s1 : ℕ → ℂ := fun n => ((((-1 : ℂ) ^ n) * (q ^ (((2 * (n ^ 2)) + (3 * n)) + 1))) / (1 - (q ^ ((2 * n) + 1))))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = ((∑' n : ℕ, s1 n) / (thetaPsi ((-q)))) := by sorry
end RamanujanLostNotebook.PartI
