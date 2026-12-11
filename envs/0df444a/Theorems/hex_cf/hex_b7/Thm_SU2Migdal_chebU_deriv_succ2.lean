-- Prove2me | Theorems.hex_cf.hex_b7.Thm_SU2Migdal_chebU_deriv_succ2
-- name    : SU2Migdal.chebU_deriv_succ2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:09:58.460411+00:00
-- url     : https://prove2.me/theorems/cfb7ddb3-05e1-5775-9254-1eaf5b3ccb46
-- title:
--   Cheb U deriv succ2 (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.chebU_deriv_succ2` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L247-L252

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.chebU_deriv_succ2 (n : Nat) (w : Int) :
    pEval (pDeriv (chebU (n + 2))) w =
      2 * pEval (chebU (n + 1)) w
      + 2 * w * pEval (pDeriv (chebU (n + 1))) w
      - pEval (pDeriv (chebU n)) w := by sorry
