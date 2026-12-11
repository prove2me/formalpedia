-- Prove2me | Theorems.hex_90.hex_f6.Thm_ExactSignedHermitianBrouwer_blowup2_K_gt_2_q_sub_1_cubed
-- name    : ExactSignedHermitianBrouwer.blowup2_K_gt_2_q_sub_1_cubed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:04:27.758979+00:00
-- url     : https://prove2.me/theorems/90f6527a-843e-51f7-a44f-898c9fd1780b
-- title:
--   Blowup2 K gt 2 q sub 1 cubed: Exact lower bound `2(q - 1)^3 < 2(q^3 + 1) - (q^2 - q + 1) = K_q` for all `q >= 1`,
-- statement:
--   Exact lower bound `2(q - 1)^3 < 2(q^3 + 1) - (q^2 - q + 1) = K_q` for all `q >= 1`,
--       guaranteeing `K_q > k` whenever `q >= (k/2)^(1/3) + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.blowup2_K_gt_2_q_sub_1_cubed` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L457-L481

theorem ExactSignedHermitianBrouwer.blowup2_K_gt_2_q_sub_1_cubed (q : Int) (hq : 1 <= q) :
    let n_q := q * q * q + 1
    let r_q := q * q - q + 1
    2 * (q - 1) * (q - 1) * (q - 1) < 2 * n_q - r_q := by sorry
