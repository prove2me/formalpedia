-- Prove2me | Theorems.hex_b2.hex_e7.Thm_RamanujanLostNotebook_PartI_entry_6_6_1
-- name    : RamanujanLostNotebook.PartI.entry_6_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:04:21.088154+00:00
-- url     : https://prove2.me/theorems/b2e7f8f0-e8ac-4d62-b295-7fc4f4cd1865
-- title:
--   Approximate location of the smallest real zero
-- statement:
--   F(a,q) is the ratio of ∑(−a)^nq^{n²}/(q;q)_n to ∑(−a)^nq^{n(n+1)}/(q;q)_n. There is a smallest real regular zero r of F(1,q) in −1<q<1, with 0<r<1; every real x satisfying −1<x<r has nonzero numerator or zero denominator. Both defining series converge at r, the ordinary fraction 1−q/(1−q²/(1−⋯)) tends to zero there, and |r−0.576148|<10^(−6). Differs from the printed source: We give “approximately” the explicit absolute tolerance 10^(−6), on the inherited analytic disk −1<q<1 with regular quotient zeros. The smallest-real scope is retained: no real x with −1<x<r is a regular zero. The book replaces the manuscript value 0.5762 by 0.576148; this refinement is the editors’. Our tolerance choice is not printed. The alternating-series term bound in the proof controls a function residual, not by itself the root displacement. The independent pre-compile audit confirms the restored real-zero scope and reports |r−0.576148|≈7.691×10^(−7), with numerator values 5.1604741600,1.3904449832,1 at q=−0.9,−0.5,0; these numerics do not prove minimality.
--
--   **Discrepancy from the printed source.** We give “approximately” the explicit absolute tolerance 10^(−6), on the inherited analytic disk −1<q<1 with regular quotient zeros. The smallest-real scope is retained: no real x with −1<x<r is a regular zero. The book replaces the manuscript value 0.5762 by 0.576148; this refinement is the editors’. Our tolerance choice is not printed. The alternating-series term bound in the proof controls a function residual, not by itself the root displacement. The independent pre-compile audit confirms the restored real-zero scope and reports |r−0.576148|≈7.691×10^(−7), with numerator values 5.1604741600,1.3904449832,1 at q=−0.9,−0.5,0; these numerics do not prove minimality.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.1, p. 165, eq. (6.6.1)–(6.6.2).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_6_1 :
    ∃ r : ℝ, ch6LeastZero 1 r ∧
      (∀ x : ℝ, -1 < x → x < r →
        ch6RRNum 1 x ≠ 0 ∨ ch6RRDen 1 x = 0) ∧
      |r - (576148 / 1000000 : ℝ)| < (1 / 1000000 : ℝ) := by sorry
end RamanujanLostNotebook.PartI
