-- Prove2me | Theorems.hex_57.hex_02.Thm_RamanujanLostNotebook_PartI_entry_8_2_1
-- name    : RamanujanLostNotebook.PartI.entry_8_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:02:44.925872+00:00
-- url     : https://prove2.me/theorems/57020701-3b9e-4733-8f01-c7ac5015ae89
-- title:
--   Cubic-root q-series product
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. For |q|<1 and either primitive cube root w, the series (-w)^n*q^(n(n+1)/2)*(wq;q)_n/(q^3;q^3)_n sums to (wq;q)_infinity*(q^2;q^3)_infinity. The second root is included by the remark following the entry.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.2.1, p. 203, eq. (8.2.10).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_8_2_1 (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    HasSum (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) *
      qPoch (w * q) q n / qPoch (q ^ 3) (q ^ 3) n)
      (qPochInf (w * q) q * qPochInf (q ^ 2) (q ^ 3)) := by sorry
end RamanujanLostNotebook.PartI
