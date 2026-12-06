-- Prove2me | Theorems.hex_62.hex_b1.Thm_RamanujanLostNotebook_PartI_entry_13_11_1_second
-- name    : RamanujanLostNotebook.PartI.entry_13_11_1_second
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:25.693218+00:00
-- url     : https://prove2.me/theorems/62b18d97-6814-4c6c-96ed-8d967f052484
-- title:
--   Precision after the second correction
-- statement:
--   For each fixed N>=1, the correction minus (y_1(N)+y_2(N)) is O(q^(3 * N * N + 3 * N)) as real q decreases to zero. y_1 and y_2 are exactly the tail ratios (13.1.8) and (13.1.9). Differs from the printed source: the unspecified higher terms are fixed by the actual indexed zero, and the printed formal congruences are expressed as fixed-index, one-sided analytic O-bounds as q tends to zero. This is our precise interpretation of the ellipsis, not a prescribed convergent list of all higher y_i(N). Independent pre-compile audit confirmation: for q=.04,.02,.01 the scaled remainders after subtracting both y_1 and y_2 are (-5.05153,-5.01282,-5.00320), (12.1761,12.0437,12.0109), (-22.3215,-22.0798,-22.0199) for N=1,2,3. The final congruence after (13.11.12), p.307, is retained; these are numerical trends, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unspecified higher terms are fixed by the actual indexed zero, and the printed formal congruences are expressed as fixed-index, one-sided analytic O-bounds as q tends to zero. This is our precise interpretation of the ellipsis, not a prescribed convergent list of all higher y_i(N). Independent pre-compile audit confirmation: for q=.04,.02,.01 the scaled remainders after subtracting both y_1 and y_2 are (-5.05153,-5.01282,-5.00320), (12.1761,12.0437,12.0109), (-22.3215,-22.0798,-22.0199) for N=1,2,3. The final congruence after (13.11.12), p.307, is retained; these are numerical trends, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.11.1, p. 307, unnumbered congruence after (13.11.12).

import Mathlib
import Definitions.hex_8e.hex_bd.Def_RamanujanLostNotebook_PartI_ch13_ch13Correction
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_53.hex_7c.Def_RamanujanLostNotebook_PartI_ch13_ch13RamY1
import Definitions.hex_95.hex_af.Def_RamanujanLostNotebook_PartI_ch13_ch13RamY2
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S

namespace RamanujanLostNotebook.PartI
theorem entry_13_11_1_second (N : ℕ) (hN : 0 < N) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => ch13Correction q N - ch13RamY1 (q : ℂ) N - ch13RamY2 (q : ℂ) N) (fun q : ℝ => q ^ (3 * N * N + 3 * N)) := by sorry
end RamanujanLostNotebook.PartI
