-- Prove2me | Theorems.hex_be.hex_f3.Thm_FiniteFreeOttoVillani_circular_spectral_gap_gt_curvature
-- name    : FiniteFreeOttoVillani.circular_spectral_gap_gt_curvature
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:23.494905+00:00
-- url     : https://prove2.me/theorems/bef3fd69-1edf-5f08-a91d-11cc309d46f9
-- title:
--   Circular spectral gap gt curvature: (16) Exact factor-of-2 gap on Circular Unitary alcove:
-- statement:
--   (16) Exact factor-of-2 gap on Circular Unitary alcove:
--       for all d >= 3, local spectral gap (d - 1)/2 strictly exceeds global curvature d/4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.circular_spectral_gap_gt_curvature` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L239-L243

theorem FiniteFreeOttoVillani.circular_spectral_gap_gt_curvature (d : Int) (hd : 3 ≤ d) :
    d < 2 * (d - 1) ∧ 4 * (d - 1) = 2 * (2 * d) - 4 := by sorry
