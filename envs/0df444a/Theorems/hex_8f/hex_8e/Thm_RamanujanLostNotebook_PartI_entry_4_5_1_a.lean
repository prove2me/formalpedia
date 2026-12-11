-- Prove2me | Theorems.hex_8f.hex_8e.Thm_RamanujanLostNotebook_PartI_entry_4_5_1_a
-- name    : RamanujanLostNotebook.PartI.entry_4_5_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:53.947041+00:00
-- url     : https://prove2.me/theorems/8f8e802a-3c4d-4e03-8e0f-7c13a29e7d19
-- title:
--   Unilateral representation, component 1
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. Write S_{r,B,D}(q)=∑_{n≥0}(−1)^n q^{(5n²+Bn+D)/2}/∏_{k=0}^n(1−q^{r+5k}). For |q|<1, (q⁵;q⁵)_∞/C(q)=S_{2,3,0}(q)−S_{3,7,2}(q). All displayed series converge absolutely; C(q) and all finite product denominators are nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.5.1, p. 121, eq. (4.5.1).

import Mathlib
import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_49.hex_e4.Def_RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_4_5_1_a (q : ℂ) (hq : ‖q‖ < 1) :
    ch04C q ≠ 0 ∧
    (∀ n : ℕ, qPoch (q ^ 2) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (ch04FiniteDenTerm 2 (3) 0 q) ∧
    (∀ n : ℕ, qPoch (q ^ 3) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (ch04FiniteDenTerm 3 (7) 2 q) ∧
    eulerF (q ^ 5) / ch04C q = (∑' n : ℕ, ch04FiniteDenTerm 2 (3) 0 q n) - (∑' n : ℕ, ch04FiniteDenTerm 3 (7) 2 q n) := by sorry
end RamanujanLostNotebook.PartI
