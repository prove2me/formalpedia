-- Prove2me | Theorems.hex_4a.hex_a6.Thm_StrongBMVStabilitySharp_sum_diag_shift_rev
-- name    : StrongBMVStabilitySharp.sum_diag_shift_rev
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:42:01.935181+00:00
-- url     : https://prove2.me/theorems/4aa67480-6184-5686-a998-50696b68504c
-- title:
--   Sum diag shift rev (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.sum_diag_shift_rev` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L843-L850

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.sum_diag_shift_rev (d : Nat) (f : Nat → Int) :
    sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f (d - i - j)))
      = sumInt (d + 1) (fun k => ((d + 1 - k : Nat) : Int) * f k) := by sorry
