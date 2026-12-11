-- Prove2me | Theorems.hex_72.hex_8f.Thm_ExactSignedHermitianBrouwer_cert_nagura_universal_floor
-- name    : ExactSignedHermitianBrouwer.cert_nagura_universal_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:04:40.019693+00:00
-- url     : https://prove2.me/theorems/728fbed6-65bc-56f8-9230-3d1c70fc942b
-- title:
--   Cert nagura universal floor: Zero-axiom certificate for the unconditional Nagura floor beating `0.540 > 0.500`
-- statement:
--   Zero-axiom certificate for the unconditional Nagura floor beating `0.540 > 0.500`
--       for every `k >= 2 * 25^3 = 31,250`:
--         * `156^3 < 2 * 125^3` (so `phi'(c) = 1 - c^3 > -1` on `[1, 156/125]`),
--         * `phi(6/5) = 6/5 - (6/5)^4 / 4 = 426 / 625` (`6 * 125 - 324 = 426`),
--         * `426 / (625 * 2^(1/3)) > 27 / 50 = 0.540` certified by `852^3 > 2 * 675^3`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExactSignedHermitianBrouwer.cert_nagura_universal_floor` from `src/lean/ExactSignedHermitianBrouwerCore.lean` (`ARR-2026-5KKKR2GY2E9MZT2S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Signed and Hermitian Brouwer Constant 3/2^(7/3)", AIRR.SCIENCE record ARR-2026-5KKKR2GY2E9MZT2S, https://airr.science/papers/ARR-2026-5KKKR2GY2E9MZT2S/ (DOI: 10.5281/zenodo.24731141) — src/lean/ExactSignedHermitianBrouwerCore.lean#L499-L509

theorem ExactSignedHermitianBrouwer.cert_nagura_universal_floor :
    ((156 : Nat) ^ 3 < 2 * 125 ^ 3) ∧
    (6 * 125 - 324 = 426) ∧
    ((852 : Nat) ^ 3 > 2 * 675 ^ 3) ∧
    (2 * 25 ^ 3 = 31250) := by sorry
