-- Prove2me | Theorems.hex_9b.hex_e6.Thm_StrongBMVStabilitySharp_l2_Bm_peak_second_diff
-- name    : StrongBMVStabilitySharp.l2_Bm_peak_second_diff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:40:28.204091+00:00
-- url     : https://prove2.me/theorems/9be69277-565f-566d-a09b-89dffd4d7c8a
-- title:
--   L2 Bm peak second diff: Exact central-peak second-difference identity for B_m at k = m - 2 (cleared by 120):
-- statement:
--   Exact central-peak second-difference identity for B_m at k = m - 2 (cleared by 120):
--       2*bNum(m, m-4) - 2*bNum(m, m-3) = 20*(m-1)*m*(2m-1) - 30*m^2*(m-1)^2 = -10*(m-1)*m*(3m^2 - 7m + 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrongBMVStabilitySharp.l2_Bm_peak_second_diff` from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L1276-L1349

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.l2_Bm_peak_second_diff (m : Int) :
    2 * bNum m (m - 4) - 2 * bNum m (m - 3)
      = 20 * (m - 1) * m * (2 * m - 1) - 30 * (m * m) * ((m - 1) * (m - 1)) := by sorry
