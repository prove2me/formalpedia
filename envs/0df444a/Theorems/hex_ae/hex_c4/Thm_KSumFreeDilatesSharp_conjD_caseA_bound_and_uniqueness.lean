-- Prove2me | Theorems.hex_ae.hex_c4.Thm_KSumFreeDilatesSharp_conjD_caseA_bound_and_uniqueness
-- name    : KSumFreeDilatesSharp.conjD_caseA_bound_and_uniqueness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:16:39.276058+00:00
-- url     : https://prove2.me/theorems/aec49ef6-4bb3-5394-ac5d-b979051d3ac1
-- title:
--   Conj D case A bound and uniqueness: Case A (`P_hi = N_hi = empty`): exact upper bound `mu(P) + mu(N) <= 1/9`
-- statement:
--   Case A (`P_hi = N_hi = empty`): exact upper bound `mu(P) + mu(N) <= 1/9`
--       (scaled by arbitrary integer `D > 0` representing `1`), AND exact uniqueness
--       forcing `a_P = a_N = 1/9`, `b_P = b_N = 1/6` (`B_2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.conjD_caseA_bound_and_uniqueness` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L438-L449

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.conjD_caseA_bound_and_uniqueness (D aP bP aN bN : Int)
    (haP : D ≤ 9 * aP)
    (haN : D ≤ 9 * aN)
    (hbP : 9 * bP + 3 * bN ≤ 2 * D)
    (hbN : 9 * bN + 3 * bP ≤ 2 * D) :
    9 * ((bP - aP) + (bN - aN)) ≤ D ∧
    (9 * ((bP - aP) + (bN - aN)) = D →
      9 * aP = D ∧ 9 * aN = D ∧ 6 * bP = D ∧ 6 * bN = D) := by sorry
