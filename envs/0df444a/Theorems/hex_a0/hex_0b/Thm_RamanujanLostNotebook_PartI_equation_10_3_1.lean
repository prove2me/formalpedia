-- Prove2me | Theorems.hex_a0.hex_0b.Thm_RamanujanLostNotebook_PartI_equation_10_3_1
-- name    : RamanujanLostNotebook.PartI.equation_10_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:39:12.483165+00:00
-- url     : https://prove2.me/theorems/a00b089a-e2ef-4eed-a6a0-7e29fbcdadf0
-- title:
--   Logarithmic asymptotic of the first series
-- statement:
--   For real 0<q<1 tending to 1, (1-q)log(sum_(n≥0)q^(n²)/(q;q)_n) tends to pi²/15. The series is evaluated with complex shared definitions and its real part is used at real q. Differs from the printed source: the unspecified approach q→1 in (10.3.1)/(10.3.2) is read as real q tending to 1 from 0<q<1; the logarithm is the real logarithm (our explicit source-domain interpretation).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unspecified approach q→1 in (10.3.1)/(10.3.2) is read as real q tending to 1 from 0<q<1; the logarithm is the real logarithm (our explicit source-domain interpretation).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.3, p. 247, eq. (10.3.1).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_3_1  : Filter.Tendsto
    (fun q : ℝ => (1 - q) * Real.log (rrG (q : ℂ)).re)
    (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)) (nhds (Real.pi ^ 2 / 15)) := by sorry
end RamanujanLostNotebook.PartI
