-- Prove2me | Theorems.hex_b5.hex_eb.Thm_RamanujanLostNotebook_PartI_entry_12_4_4
-- name    : RamanujanLostNotebook.PartI.entry_12_4_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:56.437219+00:00
-- url     : https://prove2.me/theorems/b5eb6776-2bfc-4431-b530-aa17098c36c4
-- title:
--   Difference of two quadratic series with theta correction
-- statement:
--   Let q be complex with |q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k); ramanujanTheta(x,y)=∑_{k∈ℤ}x^(k(k+1)/2)y^(k(k−1)/2); thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume ∀ n : ℕ, ((qPoch ((-a)) (q) ((n + 1))) * (qPoch (((-q) / a)) (q) (n))) ≠ 0; ∀ n : ℕ, ((qPoch (a) (q) ((n + 1))) * (qPoch ((q / a)) (q) (n))) ≠ 0; ∀ n : ℕ, ((qPoch (((-(a ^ 2)) * q)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)) ((n + 1)))) ≠ 0; (((qPochInf (((-(a ^ 2)) * q)) ((q ^ 4))) * (qPochInf (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)))) * (ramanujanTheta (((-(a ^ 2)) * (q ^ 2))) ((-1 / (a ^ 2))))) ≠ 0. Put s0(n)=((q ^ (n ^ 2)) / ((qPoch ((-a)) (q) ((n + 1))) * (qPoch (((-q) / a)) (q) (n)))) (n∈ℕ); s1(n)=((q ^ (n ^ 2)) / ((qPoch (a) (q) ((n + 1))) * (qPoch ((q / a)) (q) (n)))) (n∈ℕ); s2(n)=((q ^ (((2 * n) + 1) ^ 2)) / ((qPoch (((-(a ^ 2)) * q)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)) ((n + 1))))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, ((S0 / 2) - (S1 / 2)) = ((a * S2) + (((qPochInf ((q ^ 4)) ((q ^ 4))) * (thetaPhi (q))) / (((a * (qPochInf (((-(a ^ 2)) * q)) ((q ^ 4)))) * (qPochInf (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)))) * (ramanujanTheta (((-(a ^ 2)) * (q ^ 2))) ((-1 / (a ^ 2))))))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.4, p. 276, eq. (12.4.14).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_4_4 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((-a)) (q) ((n + 1))) * (qPoch (((-q) / a)) (q) (n))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch (a) (q) ((n + 1))) * (qPoch ((q / a)) (q) (n))) ≠ 0)
    (hd2 : ∀ n : ℕ, ((qPoch (((-(a ^ 2)) * q)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)) ((n + 1)))) ≠ 0)
    (hd3 : (((qPochInf (((-(a ^ 2)) * q)) ((q ^ 4))) * (qPochInf (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)))) * (ramanujanTheta (((-(a ^ 2)) * (q ^ 2))) ((-1 / (a ^ 2))))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => ((q ^ (n ^ 2)) / ((qPoch ((-a)) (q) ((n + 1))) * (qPoch (((-q) / a)) (q) (n))))
    let s1 : ℕ → ℂ := fun n => ((q ^ (n ^ 2)) / ((qPoch (a) (q) ((n + 1))) * (qPoch ((q / a)) (q) (n))))
    let s2 : ℕ → ℂ := fun n => ((q ^ (((2 * n) + 1) ^ 2)) / ((qPoch (((-(a ^ 2)) * q)) ((q ^ 4)) ((n + 1))) * (qPoch (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)) ((n + 1)))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      (((∑' n : ℕ, s0 n) / 2) - ((∑' n : ℕ, s1 n) / 2)) = ((a * (∑' n : ℕ, s2 n)) + (((qPochInf ((q ^ 4)) ((q ^ 4))) * (thetaPhi (q))) / (((a * (qPochInf (((-(a ^ 2)) * q)) ((q ^ 4)))) * (qPochInf (((-(q ^ 3)) / (a ^ 2))) ((q ^ 4)))) * (ramanujanTheta (((-(a ^ 2)) * (q ^ 2))) ((-1 / (a ^ 2))))))) := by sorry
end RamanujanLostNotebook.PartI
