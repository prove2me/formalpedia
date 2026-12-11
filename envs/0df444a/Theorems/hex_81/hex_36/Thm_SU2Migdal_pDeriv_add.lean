-- Prove2me | Theorems.hex_81.hex_36.Thm_SU2Migdal_pDeriv_add
-- name    : SU2Migdal.pDeriv_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:09:13.120295+00:00
-- url     : https://prove2.me/theorems/813650cc-34cb-5537-8d51-dab778da78d2
-- title:
--   P Deriv add (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pDeriv_add` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L93-L100

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pDeriv_add (p q : Poly) :
    pDeriv (pAdd p q) = pAdd (pDeriv p) (pDeriv q) := by sorry
