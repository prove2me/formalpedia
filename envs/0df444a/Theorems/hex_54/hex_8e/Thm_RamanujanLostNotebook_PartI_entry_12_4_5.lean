-- Prove2me | Theorems.hex_54.hex_8e.Thm_RamanujanLostNotebook_PartI_entry_12_4_5
-- name    : RamanujanLostNotebook.PartI.entry_12_4_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:31:51.124519+00:00
-- url     : https://prove2.me/theorems/548ee86a-437f-4a4c-94cf-302bdbe08e80
-- title:
--   Transformation with reciprocal-parameter powers
-- statement:
--   Let q be complex with |q|<1, and let a be a nonzero complex number. Conventions: qPoch(x,b,n)=∏_{k=0}^{n−1}(1−x b^k); qPochInf(x,b)=∏_{k≥0}(1−x b^k). Assume ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0; ∀ n : ℕ, ((qPoch ((q / a)) ((q ^ 2)) ((n + 1))) * (qPoch (q) ((q ^ 2)) ((n + 1)))) ≠ 0; ∀ n : ℕ, (qPoch ((a * q)) ((q ^ 2)) ((n + 1))) ≠ 0; (qPochInf ((a * q)) ((q ^ 2))) ≠ 0. Put s0(n)=(((qPoch ((-q)) (q) ((2 * n))) * (q ^ n)) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1))))) (n∈ℕ); s1(n)=((((1 / a) ^ (n + 1)) * (q ^ ((2 * n) * (n + 1)))) / ((qPoch ((q / a)) ((q ^ 2)) ((n + 1))) * (qPoch (q) ((q ^ 2)) ((n + 1))))) (n∈ℕ); s2(n)=(((qPoch ((-q)) (q) (n)) * (q ^ n)) / (qPoch ((a * q)) ((q ^ 2)) ((n + 1)))) (n∈ℕ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, ((1 + (1 / a)) * S0) = ((((qPochInf ((-q)) (q)) / (qPochInf ((a * q)) ((q ^ 2)))) * S1) + S2). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. Our correction: replace the final minus sign of (12.4.22), p.277, by plus. At q=0,a=2/3 the printed sides are 5/2 and 1/2. In (12.4.25), reindexing k=−m gives the positive term (aq;q²)_m(q;q²)_m q^(2m), so the two unilateral pieces must be added. With (12.4.24), the remaining printed proof (12.4.28) then gives the corrected formula. This is an algebraic source-proof repair, not machine checked; 50-digit agreement is numerical evidence, not a proof. No published correction is cited.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. Our correction: replace the final minus sign of (12.4.22), p.277, by plus. At q=0,a=2/3 the printed sides are 5/2 and 1/2. In (12.4.25), reindexing k=−m gives the positive term (aq;q²)_m(q;q²)_m q^(2m), so the two unilateral pieces must be added. With (12.4.24), the remaining printed proof (12.4.28) then gives the corrected formula. This is an algebraic source-proof repair, not machine checked; 50-digit agreement is numerical evidence, not a proof. No published correction is cited.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.4.5, p. 277, eq. (12.4.22).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_12_4_5 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℕ, ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd1 : ∀ n : ℕ, ((qPoch ((q / a)) ((q ^ 2)) ((n + 1))) * (qPoch (q) ((q ^ 2)) ((n + 1)))) ≠ 0)
    (hd2 : ∀ n : ℕ, (qPoch ((a * q)) ((q ^ 2)) ((n + 1))) ≠ 0)
    (hd3 : (qPochInf ((a * q)) ((q ^ 2))) ≠ 0) :
    let s0 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) ((2 * n))) * (q ^ n)) / ((qPoch ((a * q)) ((q ^ 2)) ((n + 1))) * (qPoch ((q / a)) ((q ^ 2)) ((n + 1)))))
    let s1 : ℕ → ℂ := fun n => ((((1 / a) ^ (n + 1)) * (q ^ ((2 * n) * (n + 1)))) / ((qPoch ((q / a)) ((q ^ 2)) ((n + 1))) * (qPoch (q) ((q ^ 2)) ((n + 1)))))
    let s2 : ℕ → ℂ := fun n => (((qPoch ((-q)) (q) (n)) * (q ^ n)) / (qPoch ((a * q)) ((q ^ 2)) ((n + 1))))
    Summable s0 ∧ Summable s1 ∧ Summable s2 ∧
      ((1 + (1 / a)) * (∑' n : ℕ, s0 n)) = ((((qPochInf ((-q)) (q)) / (qPochInf ((a * q)) ((q ^ 2)))) * (∑' n : ℕ, s1 n)) + (∑' n : ℕ, s2 n)) := by sorry
end RamanujanLostNotebook.PartI
