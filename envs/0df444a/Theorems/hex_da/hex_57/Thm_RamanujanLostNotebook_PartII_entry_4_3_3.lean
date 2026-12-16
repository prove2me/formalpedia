-- Prove2me | Theorems.hex_da.hex_57.Thm_RamanujanLostNotebook_PartII_entry_4_3_3
-- name    : RamanujanLostNotebook.PartII.entry_4_3_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:43:05.693582+00:00
-- url     : https://prove2.me/theorems/da577c66-7401-4348-ba2e-e9c4a9ec4454
-- title:
--   Bailey identity with odd-factor cancellation
-- statement:
--   For all complex a, b, q with |q|<1, assuming (∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0) ∧ (∀ k : ℕ, 1 + b * q ^ (2 * k + 2) ≠ 0). Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); ch04ScaledPoch(b,x,r,n)=∏_{k=0}^{n-1}(b-xr^k). Here n/2 and (n+1)/2 mean their integer floors. Let L_n=qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2)) and R_n=(-1 : ℂ) ^ n * ch04ScaledPoch b (a * q) (q ^ 2) n * qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (2 * n) * q ^ (4 * n ^ 2 + n) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) n). The series ∑L_n converges absolutely and ∑R_n converges absolutely with sum 1·∑L_n. Differs from the printed source: Our left summand cancels the common odd-b factors before division, and the right reciprocal-b block becomes a polynomial product. This retains b=0 and the removable odd-b zeros; only even a and b denominator poles are excluded.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Our left summand cancels the common odd-b factors before division, and the right reciprocal-b block becomes a polynomial product. This retains b=0 and the removable odd-b zeros; only even a and b denominator poles are excluded.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.3.3, p. 90.

import Mathlib
import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_4_3_3 (a b q : ℂ) (hq : ‖q‖ < 1)
    (hregular : (∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0) ∧ (∀ k : ℕ, 1 + b * q ^ (2 * k + 2) ≠ 0)) :
    Summable (fun n : ℕ =>
      qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2))) ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * ch04ScaledPoch b (a * q) (q ^ 2) n * qPoch q (q ^ 2) n * (1 + a * q ^ (4 * n + 1)) * a ^ (2 * n) * q ^ (4 * n ^ 2 + n) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) n))
      ((∑' n : ℕ,
        qPoch (-b * q ^ (2 * ((n + 1) / 2) + 1)) (q ^ 2) (n / 2) * a ^ n * q ^ (n * (n + 1) / 2) / (qPoch (-a * q ^ 2) (q ^ 2) n * qPoch (-b * q ^ 2) (q ^ 2) (n / 2)))) := by sorry
end RamanujanLostNotebook.PartII
