-- Prove2me | Theorems.hex_da.hex_13.Thm_StrassenSpectrumObstruction_mat_rank_directSum_le
-- name    : StrassenSpectrumObstruction.mat_rank_directSum_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:41:06.265204+00:00
-- url     : https://prove2.me/theorems/da139cd7-c3fe-59d9-b060-52c98844628c
-- title:
--   Mat rank direct Sum le: Theorem 2.2a (Real-matrix direct-sum rank subadditivity over any commutative ring)
-- statement:
--   Theorem 2.2a (Real-matrix direct-sum rank subadditivity over any commutative ring).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StrassenSpectrumObstruction.mat_rank_directSum_le` from `lean/StrassenSpectrumObstruction.lean` (`ARR-2026-3777A0KH3T81X8ZP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean#L339-L414

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem StrassenSpectrumObstruction.mat_rank_directSum_le {K : Type} (R : CommRingOps K) {m1 n1 m2 n2 r1 r2 : Nat}
    (A : Mat K m1 n1) (B : Mat K m2 n2)
    (hA : HasRankLe R A r1) (hB : HasRankLe R B r2) :
    HasRankLe R (matDirectSum R A B) (r1 + r2) := by sorry
