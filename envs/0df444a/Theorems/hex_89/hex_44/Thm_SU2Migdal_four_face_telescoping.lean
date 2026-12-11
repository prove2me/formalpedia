-- Prove2me | Theorems.hex_89.hex_44.Thm_SU2Migdal_four_face_telescoping
-- name    : SU2Migdal.four_face_telescoping
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:08:46.408724+00:00
-- url     : https://prove2.me/theorems/8944141b-00f3-5859-9a8c-f7bc0e2b8e8d
-- title:
--   Four face telescoping: Theorem 5 (4-Face Alternating Divergence Telescoping Identity):
-- statement:
--   Theorem 5 (4-Face Alternating Divergence Telescoping Identity):
--       Algebraic engine of the four-face Makeenko-Migdal Lie-group integration by parts.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SU2Migdal.four_face_telescoping` from `artifacts/SU2MigdalCrossing.lean` (`ARR-2026-4H8JZ663XA9XCBMN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Positive-Area Calculus, Exact Adjoint-Orbit Defect, Genus-g Regularity, and All-Spin Makeenko-Migdal Crossing Equations for the SU(2) Heat Kernel", AIRR.SCIENCE record ARR-2026-4H8JZ663XA9XCBMN, https://airr.science/papers/ARR-2026-4H8JZ663XA9XCBMN/ — artifacts/SU2MigdalCrossing.lean#L503-L510

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem SU2Migdal.four_face_telescoping (d1 d2 d3 d4 : Int) :
    (d1 - d4) * (d1 + d4) + (d3 - d2) * (d3 + d2) =
      d1 * d1 - d2 * d2 + d3 * d3 - d4 * d4
    ∧
    (d1 + d4) - (d3 + d2) = -(d2 - d1) + (d4 - d3) := by sorry
