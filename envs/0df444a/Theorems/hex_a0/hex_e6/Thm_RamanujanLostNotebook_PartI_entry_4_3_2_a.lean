-- Prove2me | Theorems.hex_a0.hex_e6.Thm_RamanujanLostNotebook_PartI_entry_4_3_2_a
-- name    : RamanujanLostNotebook.PartI.entry_4_3_2_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:57.089102+00:00
-- url     : https://prove2.me/theorems/a0e68eaf-db67-45ac-b870-946ea1191020
-- title:
--   Even u coefficients as a product
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For complex |q|<1, ∑_{n≥0}u_{2n}q^n=(q²;q²)_∞(−q^1;q⁵)_∞(−q^4;q⁵)_∞/φ(−q⁵), where φ(z)=∑_{t∈ℤ}z^{t²}. The series converges absolutely and φ(−q⁵)≠0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.3.2, p. 116, eq. (4.3.11).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_4_3_2_a (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-(q ^ 5)) ≠ 0 ∧
    HasSum (fun n : ℕ => (ch04U (2 * n) : ℂ) * q ^ n)
      (eulerF (q ^ 2) * qPochInf (-(q ^ 1)) (q ^ 5) * qPochInf (-(q ^ 4)) (q ^ 5) / thetaPhi (-(q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
