-- Prove2me | Theorems.hex_a7.hex_af.Thm_Airr_8S8VR8_thm2_lowlam_exact_continuum_norm
-- name    : Airr_8S8VR8.thm2_lowlam_exact_continuum_norm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T09:17:48.99474+00:00
-- url     : https://prove2.me/theorems/a7af1f9d-c1d5-5d6e-8a0d-bd62460bfb89
-- title:
--   Thm2 lowlam exact continuum norm: Theorem 2: Exact rational weights of D4_Sym_Oa4_LowLam (lam = 4):
-- statement:
--   Theorem 2: Exact rational weights of D4_Sym_Oa4_LowLam (lam = 4):
--       w_Tri = 211/60, w_Rh = -19/30, w_{2x2Tri} = 7/48, w_Hex = -7/120,
--       verifying the exact normalization identity 1*w_Tri + 6*w_Rh + 16*w_{2x2Tri} + 18*w_Hex = 1
--       cleared by 240: 4*211 + 16*35 - 6*152 - 18*14 = 844 + 560 - 912 - 252 = 240!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8S8VR8.thm2_lowlam_exact_continuum_norm` from `src/lean/Core.lean` (`ARR-2026-176BX714XG8S8VR8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Zero-Seed Infinite-Volume Gibbs Uniqueness and Exponential Decay for Four-Dimensional D_4 O(a^4) Planar-Hexagon Symanzik Actions and Complete Seven-Action V_24 ", AIRR.SCIENCE record ARR-2026-176BX714XG8S8VR8, https://airr.science/papers/ARR-2026-176BX714XG8S8VR8/ â€” src/lean/Core.lean#L36-L43

theorem Airr_8S8VR8.thm2_lowlam_exact_continuum_norm :
    (4 * 211 + 16 * 35 = 240 + 6 * 152 + 18 * 14) ∧
    (211 * 4 = 844) ∧ (19 * 8 = 152) ∧ (7 * 5 = 35) ∧ (7 * 2 = 14) := by sorry
