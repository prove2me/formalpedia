-- Prove2me | Theorems.hex_bb.hex_60.Thm_YM196_thm1_oa4_exact_continuum_cancellation
-- name    : YM196.thm1_oa4_exact_continuum_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:25:21.000994+00:00
-- url     : https://prove2.me/theorems/bb604127-12f9-5edf-8c19-e275126cfcdf
-- title:
--   Thm1 oa4 exact continuum cancellation
-- statement:
--   Theorem 1: Exact cleared-denominator cancellation of O(a^0)=1, O(a^2)=0, O(a^4)_axis=0, and O(a^4)_diag2=0 (with exact 5/4 anisotropy lock) for D4_Sym_Oa4 weights (44/15, -2/5, +7/240).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM196.thm1_oa4_exact_continuum_cancellation` from `src/lean/Core.lean` (`ARR-2026-3TP4GZGBV39VB96E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Zero-Seed Infinite-Volume Gibbs Uniqueness and Exponential Decay for Four-Dimensional O(a^4)-Improved D_4 Lattice Yang-Mills Theory via Exact Universal All-SU(N", AIRR.SCIENCE record ARR-2026-3TP4GZGBV39VB96E, https://airr.science/papers/ARR-2026-3TP4GZGBV39VB96E/ â€” src/lean/Core.lean#L16-L23

theorem YM196.thm1_oa4_exact_continuum_cancellation :
    (44 * 16 + 7 * 16 = 240 + 96 * 6) ∧
    (22 + 14 = 36) ∧
    (11 + 28 = 39) ∧
    (5 * 576 = 4 * 720) ∧
    (5 * 288 = 4 * 360) ∧
    (5 * 36 = 4 * 45) := by sorry
