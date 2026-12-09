-- Prove2me | Theorems.hex_99.hex_2e.Thm_FrontierF132_odd_cycle_c7_bidiagonal_inverse
-- name    : FrontierF132.odd_cycle_c7_bidiagonal_inverse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T00:56:29.884842+00:00
-- url     : https://prove2.me/theorems/992eccb8-c1fe-5bb1-979f-16009c2141c6
-- title:
--   Odd cycle c7 bidiagonal inverse: 6. Explicit B_{2m+1} inverse-bidiagonal identity check for m=3 (C_7):
-- statement:
--   6. Explicit B_{2m+1} inverse-bidiagonal identity check for m=3 (C_7):
--       T_3 * T_3^{-1} = I_3 over exact integers.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF132.odd_cycle_c7_bidiagonal_inverse` from `src/lean/CycleTorusDistanceSNFCore.lean` (`ARR-2026-1QX6JK9YYX952ACV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Unimodular Reduction and Exact Integral Smith Normal Forms of Distance Matrices on Arbitrary Cycle Tori and Unified Tree-Cycle-Hamming Products", AIRR.SCIENCE record ARR-2026-1QX6JK9YYX952ACV, https://airr.science/papers/ARR-2026-1QX6JK9YYX952ACV/ â€” src/lean/CycleTorusDistanceSNFCore.lean#L66-L81

theorem FrontierF132.odd_cycle_c7_bidiagonal_inverse :
    let t00 : Int := 1; let t01 : Int := 1; let t02 : Int := 0
    let t10 : Int := 0; let t11 : Int := 1; let t12 : Int := 1
    let t20 : Int := 0; let t21 : Int := 0; let t22 : Int := 1
    let i00 : Int := 1; let i01 : Int := -1; let i02 : Int := 1
    let i10 : Int := 0; let i11 : Int := 1; let i12 : Int := -1
    let i20 : Int := 0; let i21 : Int := 0; let i22 : Int := 1
    t00 * i00 + t01 * i10 + t02 * i20 = 1 ∧
    t00 * i01 + t01 * i11 + t02 * i21 = 0 ∧
    t00 * i02 + t01 * i12 + t02 * i22 = 0 ∧
    t10 * i01 + t11 * i11 + t12 * i21 = 1 ∧
    t10 * i02 + t11 * i12 + t12 * i22 = 0 ∧
    t20 * i02 + t21 * i12 + t22 * i22 = 1 := by sorry
