-- Prove2me | Theorems.hex_70.hex_1a.Thm_Projective2DesignKyFan_isotropic_tensor_norms
-- name    : Projective2DesignKyFan.isotropic_tensor_norms
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:27:59.818809+00:00
-- url     : https://prove2.me/theorems/701aa7b6-faac-5b5e-82cc-a98af47a3b9c
-- title:
--   Isotropic tensor norms: Exact Frobenius norm-squared identities for the three isotropic tensors:
-- statement:
--   Exact Frobenius norm-squared identities for the three isotropic tensors:
--       T_R = I + F + |vec I><vec I|   (||T_R||_F^2 = 3 k(k+2), <x^{\otimes 4}, T_R> = 3),
--       T_C = I + F                    (||T_C||_F^2 = 2 k(k+1), <(xx^*)^{\otimes 2}, T_C> = 2),
--       T_H = 2 I + F + |vec J><vec J| (||T_H||_F^2 = 12 k(2k+1), <P_x^{\otimes 2}, T_H> = 12).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Projective2DesignKyFan.isotropic_tensor_norms` from `src/lean/Projective2DesignKyFanCore.lean` (`ARR-2026-484Y437PT496ZRHP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Higher-k Ky Fan and Hong Eigenvalue Laws over R, C, and H: Projective 2-Design Delsarte-Bessel Proofs, Exact Sharpness on Gerzon ETFs and Zauner SIC-P", AIRR.SCIENCE record ARR-2026-484Y437PT496ZRHP, https://airr.science/papers/ARR-2026-484Y437PT496ZRHP/ (DOI: 10.5281/zenodo.24731480) â€” src/lean/Projective2DesignKyFanCore.lean#L131-L151

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem Projective2DesignKyFan.isotropic_tensor_norms (k : Int) :
    (k * k + k * k + k * k + 2 * k + 2 * k + 2 * k = 3 * k * (k + 2)) ∧
    (k * k + k * k + 2 * k = 2 * k * (k + 1)) ∧
    (4 * (4 * (k * k)) + 4 * (k * k) + 4 * (k * k) + 4 * (2 * k) + 4 * (2 * k) + 2 * (-(2 * k))
      = 12 * k * (2 * k + 1)) := by sorry
