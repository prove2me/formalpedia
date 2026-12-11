-- Prove2me | Theorems.hex_ac.hex_aa.Thm_RamanujanLostNotebook_PartI_entry_4_2_2_e
-- name    : RamanujanLostNotebook.PartI.entry_4_2_2_e
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:14.640518+00:00
-- url     : https://prove2.me/theorems/acaa5da6-495d-4d50-96fb-9c4d4b9d553c
-- title:
--   Five-section v coefficients, residue 4
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. Write T_{A,B,D}(q)=∑_{n∈ℤ}(−1)^n q^{(A n²+B n+D)/2}, and (a;r)_∞=∏_{k≥0}(1−a r^k). For complex |q|<1, ∑_{n≥0} v_{5n+4}q^n=−q^2(T_{75,41,0}(q)−q^3T_{75,59,0}(q))/(q;q)_∞. The three series converge absolutely and the product denominator is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.2, p. 109, eq. (4.2.5).

import Mathlib
import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_4_2_2_e (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (41) 0 q) ∧ Summable (ch04AlternatingTerm 75 (59) 0 q) ∧
    HasSum (fun n : ℕ => (ch04V (5 * n + 4) : ℂ) * q ^ n)
      (-(q ^ 2 * ((∑' n : ℤ, ch04AlternatingTerm 75 (41) 0 q n) - q ^ 3 * (∑' n : ℤ, ch04AlternatingTerm 75 (59) 0 q n)) / eulerF q)) := by sorry
end RamanujanLostNotebook.PartI
