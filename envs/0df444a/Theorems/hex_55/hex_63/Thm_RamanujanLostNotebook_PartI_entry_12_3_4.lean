-- Prove2me | Theorems.hex_55.hex_63.Thm_RamanujanLostNotebook_PartI_entry_12_3_4
-- name    : RamanujanLostNotebook.PartI.entry_12_3_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:49.319469+00:00
-- url     : https://prove2.me/theorems/5563422d-c4d2-4e0e-b19c-ccf54dc78602
-- title:
--   Convergent second version of the divergent identity
-- statement:
--   Let q be complex with 0<|q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k); thetaPhi(t)=∑_{k∈ℤ}t^(k²). Assume ∀ n : ℕ, ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0; ∀ n : ℤ, ((1 + (a * (q ^ n))) * (1 + ((q ^ n) / a))) ≠ 0; (((qPochInf ((q ^ 2)) ((q ^ 2))) * (qPochInf (((-a) * q)) (q))) * (qPochInf (((-q) / a)) (q))) ≠ 0. Put s0(n)=(((((-1) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n)))) (n∈ℕ); s1(n)=((((1 + (1 / a)) * (1 + a)) * (q ^ ((n * (n + 1)) / 2))) / ((1 + (a * (q ^ n))) * (1 + ((q ^ n) / a)))) (n∈ℤ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, S0 = ((((qPochInf (q) ((q ^ 2))) / (2 * (qPochInf ((q ^ 2)) ((q ^ 2))))) * S1) + (((qPochInf (q) ((q ^ 2))) * (thetaPhi ((-q)))) / ((2 * (qPochInf (((-a) * q)) (q))) * (qPochInf (((-q) / a)) (q))))). Differs from the printed source: we add the hypothesis q ≠ 0 (that is, 0<|q|<1), because the bilateral series contain integer powers q^n with n<0 in the summands and denominators, which need q≠0; the possible removable q=0 limit is not asserted.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we add the hypothesis q ≠ 0 (that is, 0<|q|<1), because the bilateral series contain integer powers q^n with n<0 in the summands and denominators, which need q≠0; the possible removable q=0 limit is not asserted.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.3.4, p. 267, eq. (12.3.7).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_12_3_4 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))) ≠ 0)
    (hd1 : ∀ n : ℤ, ((1 + (a * (q ^ n))) * (1 + ((q ^ n) / a))) ≠ 0)
    (hd2 : (((qPochInf ((q ^ 2)) ((q ^ 2))) * (qPochInf (((-a) * q)) (q))) * (qPochInf (((-q) / a)) (q))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((((-1 : ℂ) ^ n) * (qPoch (q) ((q ^ 2)) (n))) * (q ^ (n ^ 2))) / ((qPoch (((-a) * (q ^ 2))) ((q ^ 2)) (n)) * (qPoch (((-(q ^ 2)) / a)) ((q ^ 2)) (n))))
    let s1 : ℤ → ℂ := fun n => ((((1 + (1 / a)) * (1 + a)) * (q ^ ((n * (n + 1)) / 2))) / ((1 + (a * (q ^ n))) * (1 + ((q ^ n) / a))))
    Summable s0 ∧ Summable s1 ∧
      (∑' n : ℕ, s0 n) = ((((qPochInf (q) ((q ^ 2))) / (2 * (qPochInf ((q ^ 2)) ((q ^ 2))))) * (∑' n : ℤ, s1 n)) + (((qPochInf (q) ((q ^ 2))) * (thetaPhi ((-q)))) / ((2 * (qPochInf (((-a) * q)) (q))) * (qPochInf (((-q) / a)) (q))))) := by sorry
end RamanujanLostNotebook.PartI
