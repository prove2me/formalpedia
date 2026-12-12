-- Prove2me | Theorems.hex_a1.hex_e2.Thm_StrongBMVStabilitySharp_sum_lin
-- name    : StrongBMVStabilitySharp.sum_lin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:40:52.40476+00:00
-- url     : https://prove2.me/theorems/a1e2f959-315c-5c5b-9031-04ebc9730bad
-- title:
--   Sum lin (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.sum_lin` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L1768-L1778

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.sum_lin (n : Nat) : 2 * sumInt n (fun i => (i : Int)) = (n : Int) * ((n : Int) - 1) := by sorry
