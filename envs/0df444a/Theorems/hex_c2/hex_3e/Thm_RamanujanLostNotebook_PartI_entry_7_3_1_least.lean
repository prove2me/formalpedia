-- Prove2me | Theorems.hex_c2.hex_3e.Thm_RamanujanLostNotebook_PartI_entry_7_3_1_least
-- name    : RamanujanLostNotebook.PartI.entry_7_3_1_least
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:08:55.527982+00:00
-- url     : https://prove2.me/theorems/c23ee9d1-1daa-4eb5-91bb-25bbd38438cc
-- title:
--   Least even-indexed term
-- statement:
--   Differs from the printed source: we take the least term over ν=2,4,6,…, the index set of the printed expansion, and explicitly assert attainment; the proof on pp.186–187 differentiates a continuous index. The discrete ratio was checked numerically, not proved here. The pre-compile audit confirmed this disclosed even-index interpretation numerically: at x=.05 the continuous/discrete relative residuals for k=3 were −1.5830e−4/2.5016e−5; these finite comparisons do not prove the asymptotic statement. For x>0 the least even-indexed term is attained and positive. Its ratio to (k/π)√(2x/π)exp(−4π²/(kx)) tends to 1 as x tends to zero from the right. Here k=3 and χ has residue values 0,1,−1 modulo 3. Here a_ν=4Γ(ν)ζ(ν)L(ν+1,χ)/(2π/√k)^{2ν+1}, ζ(s)=∑_{n≥1}n^{-s}, and L(s,χ)=∑_{n≥1}χ(n)n^{-s} in increasing-index order; the implementation groups complete periods at s=1.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we take the least term over ν=2,4,6,…, the index set of the printed expansion, and explicitly assert attainment; the proof on pp.186–187 differentiates a continuous index. The discrete ratio was checked numerically, not proved here. The pre-compile audit confirmed this disclosed even-index interpretation numerically: at x=.05 the continuous/discrete relative residuals for k=3 were −1.5830e−4/2.5016e−5; these finite comparisons do not prove the asymptotic statement.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.1, p. 189, eq. (7.3.9).

import Mathlib
import Definitions.hex_f8.hex_31.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi3
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_b9.hex_28.Def_RamanujanLostNotebook_PartI_ch07_ch07LeastTerm
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
open Filter Asymptotics

namespace RamanujanLostNotebook.PartI
theorem entry_7_3_1_least :
    (∀ x : ℝ, 0 < x → 0 < ch07LeastTerm 3 ch07Chi3 x ∧
      ∃ n : ℕ, ch07LeastTerm 3 ch07Chi3 x =
        ch07Coefficient 3 ch07Chi3 (2 * n + 2) * x ^ (2 * n + 2)) ∧
    Filter.Tendsto
      (fun x : ℝ => ch07LeastTerm 3 ch07Chi3 x /
        ((3 : ℝ) / Real.pi * Real.sqrt (2 * x / Real.pi) *
          Real.exp (-4 * Real.pi ^ 2 / ((3 : ℝ) * x))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by sorry
end RamanujanLostNotebook.PartI
