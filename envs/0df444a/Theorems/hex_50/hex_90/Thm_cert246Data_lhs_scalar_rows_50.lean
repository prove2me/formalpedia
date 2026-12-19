-- Prove2me | Theorems.hex_50.hex_90.Thm_cert246Data_lhs_scalar_rows_50
-- name    : cert246Data.lhs_scalar_rows_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:39:04.781099+00:00
-- url     : https://prove2.me/theorems/5090aa47-06ea-5154-a162-3148eefee9ea
-- title:
--   All 51 scalar rows of the dimension 50 enlarged-simplex certificate
-- statement:
--   For each $0\leq d\leq 50$, the packed left scalar row passes its exact check. At columns $0\leq a\leq d$ the entries agree with the enlarged-simplex scalar formula for $k=50$ and $\varepsilon=1/25$. The remaining columns through $50$ are zero.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/LHS/ScalarDefs.lean and Kernel/LHSScalar.lean. Combined into a universally quantified statement.

import Definitions.hex_25.hex_f3.Def_PG246_ScalarData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem cert246Data.lhs_scalar_rows_50 (d : ℕ) (hd : d ≤ 50) :
    cert246Data.lhsScalarRowCheck 50 25 25 51 6 63 1024
      cert246Data.lhsScalarMask cert246Data.lhsScalarT d = true := by sorry
