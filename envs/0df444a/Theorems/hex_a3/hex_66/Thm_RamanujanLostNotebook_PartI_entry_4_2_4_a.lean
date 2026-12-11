-- Prove2me | Theorems.hex_a3.hex_66.Thm_RamanujanLostNotebook_PartI_entry_4_2_4_a
-- name    : RamanujanLostNotebook.PartI.entry_4_2_4_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:04:58.383843+00:00
-- url     : https://prove2.me/theorems/a366fdaf-7da5-47b0-94be-5c1931b16263
-- title:
--   Five-section u coefficients, residue 0
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. Write T_{A,B,D}(q)=∑_{n∈ℤ}(−1)^n q^{(A n²+B n+D)/2}, and (a;r)_∞=∏_{k≥0}(1−a r^k). For complex |q|<1, ∑_{n≥0} u_{5n+0}q^n=q^0(T_{75,-7,0}(q)+q^3T_{75,-43,0}(q))/(q;q)_∞. The three series converge absolutely and the product denominator is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.4, p. 112, eq. (4.2.20).

import Mathlib
import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_4_2_4_a (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (-7) 0 q) ∧ Summable (ch04AlternatingTerm 75 (-43) 0 q) ∧
    HasSum (fun n : ℕ => (ch04U (5 * n + 0) : ℂ) * q ^ n)
      ((q ^ 0 * ((∑' n : ℤ, ch04AlternatingTerm 75 (-7) 0 q n) + q ^ 3 * (∑' n : ℤ, ch04AlternatingTerm 75 (-43) 0 q n)) / eulerF q)) := by sorry
end RamanujanLostNotebook.PartI
