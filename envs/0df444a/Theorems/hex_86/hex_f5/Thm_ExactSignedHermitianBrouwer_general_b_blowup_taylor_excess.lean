-- Prove2me | Theorems.hex_86.hex_f5.Thm_ExactSignedHermitianBrouwer_general_b_blowup_taylor_excess
-- name    : ExactSignedHermitianBrouwer.general_b_blowup_taylor_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:04:10.490121+00:00
-- url     : https://prove2.me/theorems/86f5d02f-6f98-5227-91d8-3ba4660dd447
-- title:
--   General b blowup taylor excess: Exact integer Signed Brouwer Excess for the general `b`-blowup `Gamma_q^(b)`
-- statement:
--   Exact integer Signed Brouwer Excess for the general `b`-blowup `Gamma_q^(b)`
--       of Taylor's unitary regular two-graph at `K_b = N_b - r_q`:
--         `2 (K_b(N_b - 1) + r_q(b q^2 + b - 1)) = N_b(N_b - 1) + K_b(K_b + 1) + (2 b - 1) q (q - 1) r_q`.
--       Dividing by `2` gives
--         `Delta(Gamma_q^(b); K_b) = ((2 b - 1) / 2) q (q - 1) (q^2 - q + 1) = (2 b - 1) Delta(Gamma_q; k_q)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.general_b_blowup_taylor_excess` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L321-L390

theorem ExactSignedHermitianBrouwer.general_b_blowup_taylor_excess (q b : Int) :
    let n_q := q * q * q + 1
    let r_q := q * q - q + 1
    let N_b := b * n_q
    let K_b := N_b - r_q
    2 * (K_b * (N_b - 1) + r_q * (b * q * q + b - 1)) =
      N_b * (N_b - 1) + K_b * (K_b + 1) + (2 * b - 1) * q * (q - 1) * r_q := by sorry
