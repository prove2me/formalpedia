-- Prove2me | Theorems.hex_63.hex_d1.Thm_SU2Migdal_pEval_add
-- name    : SU2Migdal.pEval_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:06:51.149661+00:00
-- url     : https://prove2.me/theorems/63d1df2a-32fb-5b66-9de9-742dd0b6af3c
-- title:
--   P Eval add (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pEval_add` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L52-L59

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pEval_add (p q : Poly) (w : Int) :
    pEval (pAdd p q) w = pEval p w + pEval q w := by sorry
