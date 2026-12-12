-- Prove2me | Theorems.hex_64.hex_92.Thm_StrongBMVStabilitySharp_l2_Am_splice_and_peak
-- name    : StrongBMVStabilitySharp.l2_Am_splice_and_peak
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:40:46.514414+00:00
-- url     : https://prove2.me/theorems/64922053-8ec6-54cd-8319-c1b65013e5a4
-- title:
--   L2 Am splice and peak: Exact splice and peak second-difference identity for A_m at k = m - 3 and k = m - 2:
-- statement:
--   Exact splice and peak second-difference identity for A_m at k = m - 3 and k = m - 2:
--       (1) aNum(m, m - 3) = binom5Num(m - 3) (matching the upper tail binom(r+5, 5) identically!),
--       (2) binom5Num(m - 4) - 2*binom5Num(m - 3) + aNum(m, m - 4)
--             = -40 * m * (m - 1) * (m - 2) = 120 * cA(m, m - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrongBMVStabilitySharp.l2_Am_splice_and_peak` from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L1666-L1759

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.l2_Am_splice_and_peak (m : Int) :
    aNum m (m - 3) = binom5Num (m - 3) ∧
    binom5Num (m - 4) - 2 * binom5Num (m - 3) + aNum m (m - 4)
      = -40 * m * (m - 1) * (m - 2) := by sorry
