-- Prove2me | Theorems.hex_ab.hex_87.Thm_StrongBMVStabilitySharp_triS1_closed
-- name    : StrongBMVStabilitySharp.triS1_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:41:44.400551+00:00
-- url     : https://prove2.me/theorems/ab87b148-a1e5-51c2-91ae-0521e7e60b86
-- title:
--   Tri S1 closed (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.triS1_closed` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L1804-L1852

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.triS1_closed (m : Nat) (hm : m ≥ 1) :
    6 * triS1 m = (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) := by sorry
