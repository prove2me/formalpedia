-- Prove2me | Theorems.hex_51.hex_7e.Thm_ExactSignedHermitianBrouwer_blowup2_penalty_le_q4
-- name    : ExactSignedHermitianBrouwer.blowup2_penalty_le_q4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:04:22.169545+00:00
-- url     : https://prove2.me/theorems/517ee69b-0b9d-5ca1-b021-f2bac181b776
-- title:
--   Blowup2 penalty le q4: Exact penalty upper bound for the deleted `2`-blowup:
-- statement:
--   Exact penalty upper bound for the deleted `2`-blowup:
--       for every `q : Int` with `q >= 2`, `2 r_q(q - 1) + r_q(r_q - 1) <= q^4`,
--       since `2 r_q(q - 1) + r_q(r_q - 1) = q^4 - 2 q^2 + 3 q - 2` and `2 q^2 - 3 q + 2 >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.blowup2_penalty_le_q4` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L434-L455

theorem ExactSignedHermitianBrouwer.blowup2_penalty_le_q4 (q : Int) (hq : 2 <= q) :
    let r_q := q * q - q + 1
    2 * r_q * (q - 1) + r_q * (r_q - 1) <= q * q * q * q := by sorry
