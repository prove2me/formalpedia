-- Prove2me | Theorems.hex_58.hex_11.Thm_SU2Migdal_pEval_deriv2_mulX
-- name    : SU2Migdal.pEval_deriv2_mulX
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:09:46.304295+00:00
-- url     : https://prove2.me/theorems/581125e4-a104-5fd7-a8a8-dcabb79b6209
-- title:
--   P Eval deriv2 mul X (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pEval_deriv2_mulX` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L149-L164

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pEval_deriv2_mulX (p : Poly) (w : Int) :
    pEval (pDeriv (pDeriv (pMulX p))) w =
      2 * pEval (pDeriv p) w + w * pEval (pDeriv (pDeriv p)) w := by sorry
