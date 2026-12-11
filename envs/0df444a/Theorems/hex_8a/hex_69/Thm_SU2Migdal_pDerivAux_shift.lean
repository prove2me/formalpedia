-- Prove2me | Theorems.hex_8a.hex_69.Thm_SU2Migdal_pDerivAux_shift
-- name    : SU2Migdal.pDerivAux_shift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:07:59.04858+00:00
-- url     : https://prove2.me/theorems/8a69a141-e2ae-58db-8195-de6609b946a6
-- title:
--   P Deriv Aux shift (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pDerivAux_shift` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L132-L138

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pDerivAux_shift (k : Int) (p : Poly) :
    pDerivAux (k + 1) p = pAdd p (pDerivAux k p) := by sorry
