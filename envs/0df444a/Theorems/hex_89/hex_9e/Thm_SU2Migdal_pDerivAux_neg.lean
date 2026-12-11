-- Prove2me | Theorems.hex_89.hex_9e.Thm_SU2Migdal_pDerivAux_neg
-- name    : SU2Migdal.pDerivAux_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:07:46.920934+00:00
-- url     : https://prove2.me/theorems/899ed964-a430-5382-baba-3eb43856e9ec
-- title:
--   P Deriv Aux neg (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pDerivAux_neg` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L102-L106

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pDerivAux_neg (k : Int) (p : Poly) :
    pDerivAux k (pNeg p) = pNeg (pDerivAux k p) := by sorry
