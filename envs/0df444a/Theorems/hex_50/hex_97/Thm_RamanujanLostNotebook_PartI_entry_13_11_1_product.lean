-- Prove2me | Theorems.hex_50.hex_97.Thm_RamanujanLostNotebook_PartI_entry_13_11_1_product
-- name    : RamanujanLostNotebook.PartI.entry_13_11_1_product
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:12.037281+00:00
-- url     : https://prove2.me/theorems/50978c08-f05e-48c1-a3bf-e1e6b64af3c4
-- title:
--   Partial-theta product with the full root correction
-- statement:
--   For 0<q<1/4 and every complex a, the partial theta is the convergent product of 1+a q^(2N-1)(1+C_N), where C_N is the full correction of the indexed zero. Differs from the printed source: the unspecified higher terms are fixed by the actual indexed zero, and the printed formal congruences are expressed as fixed-index, one-sided analytic O-bounds as q tends to zero. This is our precise interpretation of the ellipsis, not a prescribed convergent list of all higher y_i(N). Independent pre-compile audit confirmation: 40 root factors versus 140 series terms at a=.7+.3i give residuals 1.24e-26,1.70e-18,6.02e-16 for q=.1,.2,.249. The actual-root interpretation of the p.305 ellipsis is retained; finite products do not prove the infinite identity or convergence.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unspecified higher terms are fixed by the actual indexed zero, and the printed formal congruences are expressed as fixed-index, one-sided analytic O-bounds as q tends to zero. This is our precise interpretation of the ellipsis, not a prescribed convergent list of all higher y_i(N). Independent pre-compile audit confirmation: 40 root factors versus 140 series terms at a=.7+.3i give residuals 1.24e-26,1.70e-18,6.02e-16 for q=.1,.2,.249. The actual-root interpretation of the p.305 ellipsis is retained; finite products do not prove the infinite identity or convergence.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.11.1, p. 305, eq. (13.1.7).

import Mathlib
import Definitions.hex_8e.hex_bd.Def_RamanujanLostNotebook_PartI_ch13_ch13Correction
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

namespace RamanujanLostNotebook.PartI
theorem entry_13_11_1_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (a : ℂ) :
    (∀ N : ℕ, 0 < N → ch13PartialRoot q N ≠ 0 ∧
      1 + ch13Correction q N ≠ 0) ∧
    Multipliable (fun n : ℕ => 1 + a * (q : ℂ) ^ (2 * n + 1) * (1 + ch13Correction q (n + 1))) ∧
    HasSum (fun n : ℕ => a ^ n * (q : ℂ) ^ (n * n))
      (∏' n : ℕ, (1 + a * (q : ℂ) ^ (2 * n + 1) * (1 + ch13Correction q (n + 1)))) := by sorry
end RamanujanLostNotebook.PartI
