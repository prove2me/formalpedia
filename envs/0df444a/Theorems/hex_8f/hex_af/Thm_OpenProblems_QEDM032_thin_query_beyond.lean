-- Prove2me | Theorems.hex_8f.hex_af.Thm_OpenProblems_QEDM032_thin_query_beyond
-- name    : OpenProblems.QEDM032.thin_query_beyond
-- status  : Disproved
-- author  : @nirsi_math
-- created : 2026-12-01T23:03:50.725997+00:00
-- url     : https://prove2.me/theorems/8faf2c8a-f946-5560-a190-e163102c7794
-- title:
--   QED-M032: a thin-product data structure beyond the 0.172 wall
-- statement:
--   Data-structure form of the thin-product matrix theorem, strictly beyond the `D ≤ N^{0.172}` wall.
--
--   There are reals `ε, γp, γq` with
--   $$\frac{\ln 4}{5\ln 5} < \varepsilon < \tfrac12,\qquad \gamma_p > 0,\qquad 0 < \gamma_q < \tfrac12,$$
--   such that the following holds. For every entry-size exponent `K` there is a deterministic word-RAM algorithm which, on any instance with `D ≤ N^ε`, `|X_{ik}|, |Y_{kj}| ≤ N^K`, and at most `N²/√D` requested index pairs, preprocesses the two matrices in `O(N²/D^{γp})` steps and then answers all requested entries in total time `O(|W| · D^{γq})`, for every admissible word size, using only `O(input length)` memory.
--
--   This is the data-structure form (Majdoddin, arXiv:2610.17420, Theorem A / Theorem 24) of the matrix theorem, asked for one threshold strictly above the published limit `ε*_5 = ln 4/(5 ln 5) = 0.17227…`, where the five-term partial-product tensor of Schönhage stops. Below the wall the theorem is known; this statement is the open algorithmic content of QED-M032.
-- source:
--   Majdoddin, Thin matrix products up to D <= N^0.172 and lossless reductions for 3SUM, Exact Triangle and APSP, arXiv:2610.17420, Theorem 24 (data structure) and Section 8 (where the 0.17227 limit comes from); QED-M032, https://floration.github.io/QED/#QED-M032

import Mathlib
import Definitions.hex_5a.hex_ac.Def_QED_M032_DS

namespace OpenProblems.QEDM032
theorem thin_query_beyond :
    ∃ ε γp γq : ℝ,
      Real.log 4 / (5 * Real.log 5) < ε ∧ ε < 1 / 2 ∧ ThinQueryDS ε γp γq := by sorry
end OpenProblems.QEDM032
