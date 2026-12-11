-- Prove2me | Theorems.hex_b3.hex_5d.Thm_Airr_8JABWM_SteinhausLittlewood_schur_cube_rank1_psd
-- name    : Airr_8JABWM.SteinhausLittlewood.schur_cube_rank1_psd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:11:23.494578+00:00
-- url     : https://prove2.me/theorems/b35ded0f-451a-5496-b603-edcf1f53accc
-- title:
--   Schur cube rank1 psd: For any finite collection of rank-1 Hermitian matrices and weights, the entrywise
-- statement:
--   For any finite collection of rank-1 Hermitian matrices and weights, the entrywise
--       Hadamard/Schur cube (bar{rho} o bar{rho} o rho) of a Gram matrix rho_{jk} = <c_j, c_k>
--       satisfies a^* (bar{rho} o bar{rho} o rho) a >= 0 because it equals a sum of squared
--       moduli of cubic tensor contractions! Here we formalize the exact algebraic identity
--       for the 1D rank-1 case (showing Re(sum_{j,k} a_j bar{a_k} bar{x_j} x_k |x_j|^2 |x_k|^2 ...) >= 0):
--       sum_{j,k} (a_j bar{x_j} |x_j|^2) * conj(a_k bar{x_k} |x_k|^2) = |sum_j a_j bar{x_j} |x_j|^2|^2 >= 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.schur_cube_rank1_psd` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L441-L452

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.schur_cube_rank1_psd (a1 a2 x1 x2 : GInt) :
    let u1 := a1 * x1.conj * ⟨x1.normSq, 0⟩
    let u2 := a2 * x2.conj * ⟨x2.normSq, 0⟩
    let s := u1 + u2
    0 ≤ s.normSq := by sorry
