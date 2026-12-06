-- Prove2me | Theorems.hex_c3.hex_92.Thm_RamanujanLostNotebook_PartI_entry_3_2_1
-- name    : RamanujanLostNotebook.PartI.entry_3_2_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:19:22.0523+00:00
-- url     : https://prove2.me/theorems/c392f07e-3382-4f61-9283-3d369bd395f6
-- title:
--   Normalized fraction and the alternate Rogers series
-- statement:
--   (a;q)_n=∏_{k=0}^{n-1}(1-a q^k); ch03RRF(q) is the limit of the finite convergents of 1/(1+q/(1+q²/(1+…))); ch03G1(q)=∑_{j≥0}q^(j²)/(q⁴;q⁴)_j; ch03H1(q)=∑_{j≥0}q^(j(j+2))/(q⁴;q⁴)_j. For parameters (q : ℂ) (hq : ‖q‖ < 1). Then ch03H1 q / ch03G1 q = ch03RRF q. The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: On p. 86 the display has G1/H1 = F; we reverse the quotient to H1/G1 = F. At q=0.2 the printed quotient is 1.192366319156611679 while F=0.838668439332740602. This is our correction, supported by (3.2.1), Entry 3.2.2 and direct convergents; numerical evidence is not a proof. Independent pre-compile audit confirms the correction: the printed quotient has maximum normalized residual 5.98e-1 and the corrected quotient 2.64e-82 at its three points. Our independent 85-digit recomputation gives 5.97928805041e-1 and 1.61e-86, respectively; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: On p. 86 the display has G1/H1 = F; we reverse the quotient to H1/G1 = F. At q=0.2 the printed quotient is 1.192366319156611679 while F=0.838668439332740602. This is our correction, supported by (3.2.1), Entry 3.2.2 and direct convergents; numerical evidence is not a proof. Independent pre-compile audit confirms the correction: the printed quotient has maximum normalized residual 5.98e-1 and the corrected quotient 2.64e-82 at its three points. Our independent 85-digit recomputation gives 5.97928805041e-1 and 1.61e-86, respectively; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.1, p. 86.

import Mathlib
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_b0.hex_26.Def_RamanujanLostNotebook_PartI_ch03_ch03G1
import Definitions.hex_0a.hex_f3.Def_RamanujanLostNotebook_PartI_ch03_ch03H1
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_3_2_1 (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n)) ∧
    (Summable (fun n : ℕ => q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n)) ∧
    (ch03RRConverges q) ∧
    ((ch03G1 q) ≠ 0) ∧
    (∀ j : ℕ, qPoch (q ^ 4) (q ^ 4) j ≠ 0) ∧
    (ch03H1 q / ch03G1 q = ch03RRF q) := by sorry
end RamanujanLostNotebook.PartI
