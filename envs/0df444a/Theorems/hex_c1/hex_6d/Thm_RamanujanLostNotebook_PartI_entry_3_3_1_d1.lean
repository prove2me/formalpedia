-- Prove2me | Theorems.hex_c1.hex_6d.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_d1
-- name    : RamanujanLostNotebook.PartI.entry_3_3_1_d1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:19:17.704909+00:00
-- url     : https://prove2.me/theorems/c16d1021-43ff-42ea-81a2-967472a77dfe
-- title:
--   Cubic fraction and an Euler-product quotient
-- statement:
--   (a;q)_∞=∏_{k≥0}(1-a q^k); eulerF(q)=(q;q)_∞, the book’s f(-q); ch03Cubic(r) is the continued-fraction limit r/(1+(r³+r⁶)/(1+(r⁶+r¹²)/(1+…))). For parameters (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0). Then 1 / ch03Cubic r + 4 * ch03Cubic r ^ 2 = 3 + eulerF r ^ 3 / (r * eulerF (r ^ 9) ^ 3). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: We write q=r^3 and use the coherent cube root r. No complex fractional power is introduced. The reciprocal or quotient is undefined at r=0, which is explicitly excluded.
--
--   **Discrepancy from the printed source.** Differs from the printed source: We write q=r^3 and use the coherent cube root r. No complex fractional power is introduced. The reciprocal or quotient is undefined at r=0, which is explicitly excluded.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 95.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_3_3_1_d1 (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    ((ch03Cubic r) ≠ 0) ∧
    (ch03CubicConverges r) ∧
    ((r * ((eulerF (r ^ 9)) ^ 3)) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - r * r ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (r ^ 9) * (r ^ 9) ^ k)) ∧
    (1 / ch03Cubic r + 4 * ch03Cubic r ^ 2 = 3 + eulerF r ^ 3 / (r * eulerF (r ^ 9) ^ 3)) := by sorry
end RamanujanLostNotebook.PartI
