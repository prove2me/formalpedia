-- Prove2me | Theorems.hex_cd.hex_a5.Thm_RamanujanLostNotebook_PartI_entry_4_3_1_a
-- name    : RamanujanLostNotebook.PartI.entry_4_3_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:22.52698+00:00
-- url     : https://prove2.me/theorems/cda52180-58a7-48ca-9160-c712d340c6ca
-- title:
--   Even v coefficients as a product
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For complex |q|<1, ∑_{n≥0}v_{2n}q^n=(q²;q²)_∞(−q^2;q⁵)_∞(−q^3;q⁵)_∞/φ(−q⁵), where φ(z)=∑_{t∈ℤ}z^{t²}. The series converges absolutely and φ(−q⁵)≠0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.3.1, p. 114, eq. (4.3.1).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_4_3_1_a (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-(q ^ 5)) ≠ 0 ∧
    HasSum (fun n : ℕ => (ch04V (2 * n) : ℂ) * q ^ n)
      (eulerF (q ^ 2) * qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) / thetaPhi (-(q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
