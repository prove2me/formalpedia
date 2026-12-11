-- Prove2me | Theorems.hex_97.hex_04.Thm_RamanujanLostNotebook_PartI_entry_4_5_1_c
-- name    : RamanujanLostNotebook.PartI.entry_4_5_1_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:37.439018+00:00
-- url     : https://prove2.me/theorems/97040b42-c24b-433b-a672-aaf1af7d7bc2
-- title:
--   Unilateral representation, component 3
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. Write S_{r,B,D}(q)=∑_{n≥0}(−1)^n q^{(5n²+Bn+D)/2}/∏_{k=0}^n(1−q^{r+5k}). For complex |q|<1, S_{3,7,2}(q)=½∑_{n≥0}(−1)^n q^{(15n²+7n)/2}(1+q^{8n+4})+½∑_{n≥0}(−1)^n q^{(15n²+13n+2)/2}(1+q^{2n+1})−(q⁵;q⁵)_∞/(2C(q)). All displayed series converge absolutely; C(q) and all finite product denominators are nonzero. Differs from the printed source: Equations (4.5.3)–(4.5.4), p.121, print 5n² in both right-hand sums; we use 15n², as the final proof on p.123 does. At q=0.2 each printed expression has absolute error 0.0000320413525605896656719404, while the changed expression agrees to more than 43 digits. The first printed coefficient error is at q^6. This is our reconciliation of statement and proof; numerical/finite evidence, not a proof, and no published erratum is cited. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 3.11150763893e-61; finite numerical evidence, not a proof. All 31 coefficients through degree 30 also agree by the revision’s exact rational calculation.
--
--   **Discrepancy from the printed source.** Equations (4.5.3)–(4.5.4), p.121, print 5n² in both right-hand sums; we use 15n², as the final proof on p.123 does. At q=0.2 each printed expression has absolute error 0.0000320413525605896656719404, while the changed expression agrees to more than 43 digits. The first printed coefficient error is at q^6. This is our reconciliation of statement and proof; numerical/finite evidence, not a proof, and no published erratum is cited. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 3.11150763893e-61; finite numerical evidence, not a proof. All 31 coefficients through degree 30 also agree by the revision’s exact rational calculation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.5.1, p. 121, eq. (4.5.3).

import Mathlib
import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_49.hex_e4.Def_RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_4_5_1_c (q : ℂ) (hq : ‖q‖ < 1) :
    ch04C q ≠ 0 ∧ (∀ n : ℕ, qPoch (q ^ 3) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (fun n : ℕ => ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) ∧ Summable (fun n : ℕ => ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) ∧
    HasSum (ch04FiniteDenTerm 3 7 2 q)
      ((1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 7 0 q (n : ℤ) * (1 + q ^ (8 * n + 4))) +
      (1 / 2 : ℂ) * (∑' n : ℕ, ch04AlternatingTerm 15 13 2 q (n : ℤ) * (1 + q ^ (2 * n + 1))) - eulerF (q ^ 5) / (2 * ch04C q)) := by sorry
end RamanujanLostNotebook.PartI
