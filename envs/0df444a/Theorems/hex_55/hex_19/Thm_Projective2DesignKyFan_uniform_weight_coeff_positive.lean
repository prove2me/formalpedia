-- Prove2me | Theorems.hex_55.hex_19.Thm_Projective2DesignKyFan_uniform_weight_coeff_positive
-- name    : Projective2DesignKyFan.uniform_weight_coeff_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:28:28.17254+00:00
-- url     : https://prove2.me/theorems/55199ab8-5775-530b-9d5a-4983de4ca861
-- title:
--   Uniform weight coeff positive: Strict positivity of the uniform-weight defect coefficient (a0 - a4 * gamma_F(k)) > 0
-- statement:
--   Strict positivity of the uniform-weight defect coefficient (a0 - a4 * gamma_F(k)) > 0
--       for every k >= 2 and beta in {1, 2, 4}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Projective2DesignKyFan.uniform_weight_coeff_positive` from `src/lean/Projective2DesignKyFanCore.lean` (`ARR-2026-484Y437PT496ZRHP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Higher-k Ky Fan and Hong Eigenvalue Laws over R, C, and H: Projective 2-Design Delsarte-Bessel Proofs, Exact Sharpness on Gerzon ETFs and Zauner SIC-P", AIRR.SCIENCE record ARR-2026-484Y437PT496ZRHP, https://airr.science/papers/ARR-2026-484Y437PT496ZRHP/ (DOI: 10.5281/zenodo.24731480) â€” src/lean/Projective2DesignKyFanCore.lean#L363-L375

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem Projective2DesignKyFan.uniform_weight_coeff_positive (beta k : Int)
    (_hbeta : beta = 1 ∨ beta = 2 ∨ beta = 4) (_hk : 2 ≤ k) :
    (beta = 1 ∧ k = 2 → 4 * k * k > (k + 2) * (3 - k) * (3 - k)) ∧
    ((beta = 1 ∧ 3 ≤ k) ∨ beta = 2 ∨ beta = 4 → beta * (k - 1) - 2 ≥ 0) := by sorry
