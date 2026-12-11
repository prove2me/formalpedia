-- Prove2me | Theorems.hex_8a.hex_de.Thm_RamanujanLostNotebook_PartI_entry_4_2_3
-- name    : RamanujanLostNotebook.PartI.entry_4_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:05:18.989977+00:00
-- url     : https://prove2.me/theorems/8ade4cd4-453a-4263-a89e-7f51fe3a1935
-- title:
--   Bilateral theta expansion of 1/C
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. Write T_{A,B,D}(q)=∑_{n∈ℤ}(−1)^n q^{(A n²+B n+D)/2}, and (a;r)_∞=∏_{k≥0}(1−a r^k). For every complex q with |q|<1, 1/C(q)=(T_{15,-7,0}(q)-q T_{15,13,0}(q))/(q^5;q^5)_∞. Both theta series converge absolutely and the product denominator and C(q) are nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.3, p. 112.

import Mathlib
import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_4_2_3 (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF (q ^ 5) ≠ 0 ∧ ch04C q ≠ 0 ∧
    Summable (ch04AlternatingTerm 15 (-7) 0 q) ∧ Summable (ch04AlternatingTerm 15 (13) 0 q) ∧
    1 / ch04C q = ((∑' n : ℤ, ch04AlternatingTerm 15 (-7) 0 q n) - q * (∑' n : ℤ, ch04AlternatingTerm 15 (13) 0 q n)) / eulerF (q ^ 5) := by sorry
end RamanujanLostNotebook.PartI
