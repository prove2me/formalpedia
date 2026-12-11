-- Prove2me | Theorems.hex_4f.hex_62.Thm_SU2Migdal_chebU_deriv2_succ2
-- name    : SU2Migdal.chebU_deriv2_succ2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:10:04.342216+00:00
-- url     : https://prove2.me/theorems/4f62cea1-c7d8-5c68-950d-1dad7db61fbf
-- title:
--   Cheb U deriv2 succ2 (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.chebU_deriv2_succ2` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L254-L260

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.chebU_deriv2_succ2 (n : Nat) (w : Int) :
    pEval (pDeriv (pDeriv (chebU (n + 2)))) w =
      4 * pEval (pDeriv (chebU (n + 1))) w
      + 2 * w * pEval (pDeriv (pDeriv (chebU (n + 1)))) w
      - pEval (pDeriv (pDeriv (chebU n))) w := by sorry
