-- Prove2me | Theorems.hex_56.hex_cb.Thm_SU2Migdal_sl2_trace_sq_prod
-- name    : SU2Migdal.sl2_trace_sq_prod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:08:34.291492+00:00
-- url     : https://prove2.me/theorems/56cb2b6a-bded-5e43-86e7-3131bcf63ea3
-- title:
--   Sl2 trace sq prod (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.sl2_trace_sq_prod` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L482-L489

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.sl2_trace_sq_prod (A B : IntMat2) (hA : IntMat2.det A = 1) (hB : IntMat2.det B = 1) :
    let X := IntMat2.tr A
    let Y := IntMat2.tr B
    let Z := IntMat2.tr (IntMat2.mul A B)
    IntMat2.tr (IntMat2.mul (IntMat2.mul A A) (IntMat2.mul B B)) =
      X * Y * Z - X * X - Y * Y + 2 := by sorry
