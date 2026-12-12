-- Prove2me | Theorems.hex_5a.hex_81.Thm_MacWilliamsChi2Coding_cert_non_fsd_half_rate_equidivergence
-- name    : MacWilliamsChi2Coding.cert_non_fsd_half_rate_equidivergence
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:32:13.602428+00:00
-- url     : https://prove2.me/theorems/5a81fbd1-3bfd-5200-baeb-d232b5fe3ae0
-- title:
--   Cert non fsd half rate equidivergence (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.cert_non_fsd_half_rate_equidivergence` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1362-L1370

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.cert_non_fsd_half_rate_equidivergence :
    checkDualOrthogonal 2 G_halfRateNonFSD63 G_halfRateNonFSD63_dual = true ∧
    checkDualOrthogonal 2 G_halfRateNonFSD63 G_halfRateNonFSD63 = false ∧
    weightEnumFromGen 2 6 G_halfRateNonFSD63 = [1, 1, 1, 2, 1, 1, 1] ∧
    weightEnumFromGen 2 6 G_halfRateNonFSD63_dual = [1, 0, 4, 0, 3, 0, 0] ∧
    checkMacWilliams 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true ∧
    checkPlessMoments 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true ∧
    checkChi2Parseval 6 3 2 [1, 1, 1, 2, 1, 1, 1] [1, 0, 4, 0, 3, 0, 0] = true := by sorry
