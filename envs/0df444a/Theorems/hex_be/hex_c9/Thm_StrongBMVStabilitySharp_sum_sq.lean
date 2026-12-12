-- Prove2me | Theorems.hex_be.hex_c9.Thm_StrongBMVStabilitySharp_sum_sq
-- name    : StrongBMVStabilitySharp.sum_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:41:01.177946+00:00
-- url     : https://prove2.me/theorems/bec9ace4-8351-5e56-bf5d-e3d62e53d719
-- title:
--   Sum sq (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.sum_sq` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L1780-L1802

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.sum_sq (n : Nat) :
    6 * sumInt n (fun i => (i : Int) * (i : Int)) = (n : Int) * ((n : Int) - 1) * (2 * (n : Int) - 1) := by sorry
