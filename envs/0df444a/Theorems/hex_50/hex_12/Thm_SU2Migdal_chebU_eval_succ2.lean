-- Prove2me | Theorems.hex_50.hex_12.Thm_SU2Migdal_chebU_eval_succ2
-- name    : SU2Migdal.chebU_eval_succ2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:09:52.549135+00:00
-- url     : https://prove2.me/theorems/5012e59a-3d01-57ec-9495-b4b261ae77d3
-- title:
--   Cheb U eval succ2 (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.chebU_eval_succ2` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L243-L245

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.chebU_eval_succ2 (n : Nat) (w : Int) :
    pEval (chebU (n + 2)) w = 2 * w * pEval (chebU (n + 1)) w - pEval (chebU n) w := by sorry
