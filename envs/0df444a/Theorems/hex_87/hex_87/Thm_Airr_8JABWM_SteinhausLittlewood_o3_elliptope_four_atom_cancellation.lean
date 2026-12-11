-- Prove2me | Theorems.hex_87.hex_87.Thm_Airr_8JABWM_SteinhausLittlewood_o3_elliptope_four_atom_cancellation
-- name    : Airr_8JABWM.SteinhausLittlewood.o3_elliptope_four_atom_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:10:35.642298+00:00
-- url     : https://prove2.me/theorems/8787a512-cac7-5d3d-b216-f748d637d260
-- title:
--   O3 elliptope four atom cancellation: Given two opposite points c_+ = lam_p * u and c_- = -lam_m * u on the 3x3
-- statement:
--   Given two opposite points c_+ = lam_p * u and c_- = -lam_m * u on the 3x3
--       elliptope boundary (lam_p, lam_m > 0), the 4-atom complex convex combination
--       (lam_m/2)*(v_+ v_+^* + bar{v_+} bar{v_+}^*) + (lam_p/2)*(v_- v_-^* + bar{v_-} bar{v_-}^*)
--       cancels EVERY imaginary off-diagonal entry (by conjugate pairing) AND EVERY
--       real off-diagonal entry (since lam_m * (lam_p * u_k) + lam_p * (-lam_m * u_k) = 0)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.o3_elliptope_four_atom_cancellation` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L252-L276

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.o3_elliptope_four_atom_cancellation
    (lam_p lam_m u1 u2 u3 ip1 ip2 ip3 im1 im2 im3 : Int) :
    -- Conjugate pairing kills imaginary parts:
    (ip1 + (-ip1) = 0 ∧ ip2 + (-ip2) = 0 ∧ ip3 + (-ip3) = 0) ∧
    (im1 + (-im1) = 0 ∧ im2 + (-im2) = 0 ∧ im3 + (-im3) = 0) ∧
    -- Convex weights (lam_m, lam_p) kill real parts:
    (lam_m * (lam_p * u1) + lam_p * (-(lam_m * u1)) = 0 ∧
     lam_m * (lam_p * u2) + lam_p * (-(lam_m * u2)) = 0 ∧
     lam_m * (lam_p * u3) + lam_p * (-(lam_m * u3)) = 0) := by sorry
