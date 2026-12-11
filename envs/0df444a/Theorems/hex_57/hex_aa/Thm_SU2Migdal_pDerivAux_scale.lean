-- Prove2me | Theorems.hex_57.hex_aa.Thm_SU2Migdal_pDerivAux_scale
-- name    : SU2Migdal.pDerivAux_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:07:52.700853+00:00
-- url     : https://prove2.me/theorems/57aaabef-4b99-565a-b325-21cbc0ea7ff4
-- title:
--   P Deriv Aux scale (ARR-2026-4H8JZ663XA9XCBMN)
-- statement:
--   Formalized theorem `SU2Migdal.pDerivAux_scale` from **Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel** (`ARR-2026-4H8JZ663XA9XCBMN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L118-L124

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.pDerivAux_scale (c k : Int) (p : Poly) :
    pDerivAux k (pScale c p) = pScale c (pDerivAux k p) := by sorry
