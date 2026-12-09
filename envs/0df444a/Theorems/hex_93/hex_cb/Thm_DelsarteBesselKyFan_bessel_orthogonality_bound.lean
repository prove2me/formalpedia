-- Prove2me | Theorems.hex_93.hex_cb.Thm_DelsarteBesselKyFan_bessel_orthogonality_bound
-- name    : DelsarteBesselKyFan.bessel_orthogonality_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:18:48.035108+00:00
-- url     : https://prove2.me/theorems/93cbf584-fa2d-5c66-90b6-c7c6ec88264b
-- title:
--   Bessel orthogonality bound: Theorem 5 (Exact Zero-Division Bessel Orthogonality Bound `S0^2 + S1^2 ≤ W * n`):
-- statement:
--   Theorem 5 (Exact Zero-Division Bessel Orthogonality Bound `S0^2 + S1^2 ≤ W * n`):
--   Setting `S0 = sumC xs`, `S1 = sumY xs`, if `sumC2 xs = W > 0`, `sumCY xs = 0`, and `sumY2 xs ≤ W`,
--   then `W * (S0^2 + S1^2) ≤ W^2 * n`, i.e., `S0^2 + S1^2 ≤ W * n` (at `W = 2`: `S0^2 + S1^2 ≤ 2 * n`)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DelsarteBesselKyFan.bessel_orthogonality_bound` from `src/lean/DelsarteBesselKyFanCore.lean` (`ARR-2026-7BEZVJMZVH9X9RAH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real, Complex, and Quaternionic Ky Fan Adjacency Laws: Delsarte-Bessel Proofs of (4/3)n - 2 and ((1+sqrt(3))/2)n - 2, SIC-POVM Rigidity, and Higher-k Quan", AIRR.SCIENCE record ARR-2026-7BEZVJMZVH9X9RAH, https://airr.science/papers/ARR-2026-7BEZVJMZVH9X9RAH/ (DOI: 10.5281/zenodo.24731517) â€” src/lean/DelsarteBesselKyFanCore.lean#L273-L303

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH

open DelsarteBesselKyFan

theorem DelsarteBesselKyFan.bessel_orthogonality_bound (W : Int) (xs : List (Int × Int))
    (hW : 0 < W) (hC2 : sumC2 xs = W) (hCY : sumCY xs = 0) (hY2 : sumY2 xs ≤ W) :
    sumC xs * sumC xs + sumY xs * sumY xs ≤ W * lenPairs xs := by sorry
