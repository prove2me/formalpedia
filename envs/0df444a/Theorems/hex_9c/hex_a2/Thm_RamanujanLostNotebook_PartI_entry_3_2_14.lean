-- Prove2me | Theorems.hex_9c.hex_a2.Thm_RamanujanLostNotebook_PartI_entry_3_2_14
-- name    : RamanujanLostNotebook.PartI.entry_3_2_14
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:20:29.53082+00:00
-- url     : https://prove2.me/theorems/9ca2e3a6-c16f-4294-a5d9-56ae0ee6036e
-- title:
--   Rogers modular equation 5
-- statement:
--   ch03RRF(q) is the limit of the finite convergents of 1/(1+q/(1+q²/(1+…))). For parameters (r : ℂ) (hr : ‖r‖ < 1). Let u=r * ch03RRF (r ^ 5), v=r ^ 5 * ch03RRF (r ^ 25). Then u ^ 5 = v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) / (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: We parameterize q=r^5 and use the same r for q^(1/5) and its powers; no independent fifth roots are permitted. This is the explicit coherent-branch reading of the printed fractions.
--
--   **Discrepancy from the printed source.** Differs from the printed source: We parameterize q=r^5 and use the same r for q^(1/5) and its powers; no independent fifth roots are permitted. This is the explicit coherent-branch reading of the printed fractions.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.14, p. 93.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_14 (r : ℂ) (hr : ‖r‖ < 1) :
  let u : ℂ := r * ch03RRF (r ^ 5)
  let v : ℂ := r ^ 5 * ch03RRF (r ^ 25)
  (ch03RRConverges (r ^ 5)) ∧
  (ch03RRConverges (r ^ 25)) ∧
  (((((1 + (3 * v)) + (4 * (v ^ 2))) + (2 * (v ^ 3))) + (v ^ 4)) ≠ 0) ∧
  (u ^ 5 = v * (1 - 2 * v + 4 * v ^ 2 - 3 * v ^ 3 + v ^ 4) / (1 + 3 * v + 4 * v ^ 2 + 2 * v ^ 3 + v ^ 4)) := by sorry
end RamanujanLostNotebook.PartI
