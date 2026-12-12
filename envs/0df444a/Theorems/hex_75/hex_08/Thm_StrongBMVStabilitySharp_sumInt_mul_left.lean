-- Prove2me | Theorems.hex_75.hex_08.Thm_StrongBMVStabilitySharp_sumInt_mul_left
-- name    : StrongBMVStabilitySharp.sumInt_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:39:25.879513+00:00
-- url     : https://prove2.me/theorems/75087a90-d436-5d30-bc96-004a07117dbb
-- title:
--   Sum Int mul left (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.sumInt_mul_left` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L192-L196

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by sorry
