-- Prove2me | Theorems.hex_6b.hex_2a.Thm_MacWilliamsChi2Coding_cert_tetracode_4_2_3_mds_self_dual
-- name    : MacWilliamsChi2Coding.cert_tetracode_4_2_3_mds_self_dual
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:32:19.081053+00:00
-- url     : https://prove2.me/theorems/6b2a3c85-e7bd-5d6a-b804-8ab660b2f975
-- title:
--   Cert tetracode 4 2 3 mds self dual (ARR-2026-1KNKW23FZ89Y783W)
-- statement:
--   Formalized theorem `MacWilliamsChi2Coding.cert_tetracode_4_2_3_mds_self_dual` from **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1372-L1378

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.cert_tetracode_4_2_3_mds_self_dual :
    checkDualOrthogonal 3 G_tetracode42 G_tetracode42 = true ∧
    weightEnumFromGen 3 4 G_tetracode42 = [1, 0, 0, 8, 0] ∧
    checkMacWilliams 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true ∧
    checkPlessMoments 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true ∧
    checkChi2Parseval 4 2 3 [1, 0, 0, 8, 0] [1, 0, 0, 8, 0] = true := by sorry
