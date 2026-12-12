-- Prove2me | Theorems.hex_d7.hex_57.Thm_StrongBMVStabilitySharp_sum_diag_shift_sum
-- name    : StrongBMVStabilitySharp.sum_diag_shift_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:42:08.139517+00:00
-- url     : https://prove2.me/theorems/d757b6ad-c501-5214-aa84-60b2106a292c
-- title:
--   Sum diag shift sum (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.sum_diag_shift_sum` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L852-L864

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.sum_diag_shift_sum (d : Nat) (f : Nat → Int) :
    sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun _ => f (d - i)))
      = sumInt (d + 1) (fun s => ((s + 1 : Nat) : Int) * f s) := by sorry
