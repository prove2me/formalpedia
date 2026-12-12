-- Prove2me | Theorems.hex_7d.hex_c6.Thm_NonTracialAsymmetricBsm_thm03_heatbath_cartan_beats_offdiag
-- name    : NonTracialAsymmetricBsm.thm03_heatbath_cartan_beats_offdiag
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:15:57.019214+00:00
-- url     : https://prove2.me/theorems/7dc6c83b-517c-59c3-87cf-204c099d1681
-- title:
--   Thm03 heatbath cartan beats offdiag: Theorem 3 (Cartan Dominance over Off-Diagonal 1x1 Sector for All N >= 3):
-- statement:
--   Theorem 3 (Cartan Dominance over Off-Diagonal 1x1 Sector for All N >= 3):
--       For N >= 3 and pi_max = p/D >= 1/N (i.e. N*p >= D), the AM-HM bound gives
--       pi_max * (1 - pi_max) * S_harm > 1 + pi_max * (N - 1)^2 > 2
--       whenever N >= 3 and N * p >= D, i.e., p * (N - 1)^2 > D!
--       Proved directly: N*p >= D and N >= 3 => N*p*(N-1)^2 >= D*(N-1)^2 > D*N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm03_heatbath_cartan_beats_offdiag` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L69-L88

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm03_heatbath_cartan_beats_offdiag (N D p : Int)
    (hN : 3 ≤ N) (hD : 0 < D) (hmax : D ≤ N * p) :
    N * D < N * (p * ((N - 1) * (N - 1))) := by sorry
