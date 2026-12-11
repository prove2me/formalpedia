-- Prove2me | Theorems.hex_82.hex_93.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_b1
-- name    : RamanujanLostNotebook.PartI.entry_3_3_1_b1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:19:23.8371+00:00
-- url     : https://prove2.me/theorems/8293adbc-697d-4342-bd5c-1c5f17e3f27f
-- title:
--   Cubic fraction and psi at a cube root
-- statement:
--   thetaPsi(q)=∑_{j≥0}q^(j(j+1)/2); ch03Cubic(r) is the continued-fraction limit r/(1+(r³+r⁶)/(1+(r⁶+r¹²)/(1+…))). For parameters (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0). Then 1 / ch03Cubic r = thetaPsi r / (r * thetaPsi (r ^ 9)) - 1. The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: The book corrects the manuscript denominator ψ(q) to ψ(q^3) on p. 95. We state that corrected display with q=r^3 and the coherent cube root r. The reciprocal or quotient is undefined at r=0, which is explicitly excluded. Independent pre-compile audit confirms the book correction and coherent root: the printed book formula has maximum normalized residual 1.68e-81, while the manuscript variant reaches 2.08e-1; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: The book corrects the manuscript denominator ψ(q) to ψ(q^3) on p. 95. We state that corrected display with q=r^3 and the coherent cube root r. The reciprocal or quotient is undefined at r=0, which is explicitly excluded. Independent pre-compile audit confirms the book correction and coherent root: the printed book formula has maximum normalized residual 1.68e-81, while the manuscript variant reaches 2.08e-1; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_3_3_1_b1 (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    ((ch03Cubic r) ≠ 0) ∧
    (ch03CubicConverges r) ∧
    ((r * (thetaPsi (r ^ 9))) ≠ 0) ∧
    (Summable (fun j : ℕ => r ^ (j * (j + 1) / 2))) ∧
    (Summable (fun j : ℕ => (r ^ 9) ^ (j * (j + 1) / 2))) ∧
    (1 / ch03Cubic r = thetaPsi r / (r * thetaPsi (r ^ 9)) - 1) := by sorry
end RamanujanLostNotebook.PartI
