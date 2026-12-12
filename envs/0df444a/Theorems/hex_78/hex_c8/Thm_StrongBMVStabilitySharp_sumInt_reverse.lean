-- Prove2me | Theorems.hex_78.hex_c8.Thm_StrongBMVStabilitySharp_sumInt_reverse
-- name    : StrongBMVStabilitySharp.sumInt_reverse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:41:09.166432+00:00
-- url     : https://prove2.me/theorems/78c87ef9-b1b5-54c3-bbac-d2e6aa7a6b49
-- title:
--   Sum Int reverse (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.sumInt_reverse` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L221-L236

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.sumInt_reverse (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by sorry
