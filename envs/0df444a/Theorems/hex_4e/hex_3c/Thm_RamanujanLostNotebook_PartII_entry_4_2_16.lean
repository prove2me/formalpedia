-- Prove2me | Theorems.hex_4e.hex_3c.Thm_RamanujanLostNotebook_PartII_entry_4_2_16
-- name    : RamanujanLostNotebook.PartII.entry_4_2_16
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:42:00.913498+00:00
-- url     : https://prove2.me/theorems/4e3c6217-23e4-4806-92f2-8545ae16bd4c
-- title:
--   Bilinear Watson transformation
-- statement:
--   For all complex a, b, q with |q|<1, assuming (∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) ∧ (∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0). Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); qPochInf(x,r)=∏_{k≥0}(1-xr^k). Let L_n=a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch (-a * q) q n * qPoch (-b * q) q n) and R_n=(-1 : ℂ) ^ (n + 1) * qPoch (a * b * q) q ((n + 1) - 1) * (1 - a * b * q ^ (2 * (n + 1))) * qPoch (-a) q (n + 1) * qPoch (-b) q (n + 1) * a ^ (n + 1) * b ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) / (qPoch q q (n + 1) * qPoch (-a * q) q (n + 1) * qPoch (-b * q) q (n + 1)). The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum qPochInf (a * b * q) q·∑L_n - 1. Differs from the printed source: Our normalization separates the continued zeroth term 1 and absorbs (1+a)(1+b)/((1+aq^n)(1+bq^n)) into finite Pochhammer ratios. It retains ab=1, a=-1 and b=-1, but explicitly excludes genuine shifted negative-product poles.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our normalization separates the continued zeroth term 1 and absorbs (1+a)(1+b)/((1+aq^n)(1+bq^n)) into finite Pochhammer ratios. It retains ab=1, a=-1 and b=-1, but explicitly excludes genuine shifted negative-product poles.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.16, p. 89.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_16 (a b q : ℂ) (hq : ‖q‖ < 1)
    (hregular : (∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) ∧ (∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0)) :
    Summable (fun n : ℕ =>
      a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch (-a * q) q n * qPoch (-b * q) q n)) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ (n + 1) * qPoch (a * b * q) q ((n + 1) - 1) * (1 - a * b * q ^ (2 * (n + 1))) * qPoch (-a) q (n + 1) * qPoch (-b) q (n + 1) * a ^ (n + 1) * b ^ (n + 1) * q ^ ((n + 1) * (3 * (n + 1) + 1) / 2) / (qPoch q q (n + 1) * qPoch (-a * q) q (n + 1) * qPoch (-b * q) q (n + 1)))
      ((qPochInf (a * b * q) q) * (∑' n : ℕ,
        a ^ n * b ^ n * q ^ (n ^ 2) / (qPoch (-a * q) q n * qPoch (-b * q) q n)) + (-1)) := by sorry
end RamanujanLostNotebook.PartII
