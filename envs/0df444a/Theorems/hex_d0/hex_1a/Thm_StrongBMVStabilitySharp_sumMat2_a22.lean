-- Prove2me | Theorems.hex_d0.hex_1a.Thm_StrongBMVStabilitySharp_sumMat2_a22
-- name    : StrongBMVStabilitySharp.sumMat2_a22
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:39:02.430636+00:00
-- url     : https://prove2.me/theorems/d01a5e5c-a814-57cc-aabb-4cb94d191630
-- title:
--   Sum Mat2 a22 (ARR-2026-33E6B3RX2W8ZYRMA)
-- statement:
--   Formalized theorem `StrongBMVStabilitySharp.sumMat2_a22` from **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/StrongBMVStabilitySharp.lean` (`ARR-2026-33E6B3RX2W8ZYRMA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean#L172-L176

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem StrongBMVStabilitySharp.sumMat2_a22 (n : Nat) (f : Nat → Mat2) :
    (sumMat2 n f).a22 = sumInt n (fun i => (f i).a22) := by sorry
