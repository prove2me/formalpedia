-- Prove2me | Theorems.hex_d0.hex_7e.Thm_SetColoringErdosGyarfasSharp_moon_moser_divisor_convex_chord_upper_bound
-- name    : SetColoringErdosGyarfasSharp.moon_moser_divisor_convex_chord_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:34:18.399103+00:00
-- url     : https://prove2.me/theorems/d07eb2c1-fe74-5877-83ae-266bc9bf41e1
-- title:
--   Moon moser divisor convex chord upper bound: Theorem 27 (Universal Finite-n Convex-Interpolation Upper Bound Between p=3 Divisor Breakpoints):
-- statement:
--   Theorem 27 (Universal Finite-n Convex-Interpolation Upper Bound Between p=3 Divisor Breakpoints):
--       For ANY n >= 4 and ANY two divisors r1 < r2 of n (2 <= r1 < r2 <= n/2, n = r1*k1 = r2*k2),
--       and ANY rational lambda = lamNum / lamDen in [lambda_{r1}(n), lambda_{r2}(n)],
--       explicitly mixing bar(T(n, r1)) and bar(T(n, r2)) yields a feasible 2-type LP solution
--       with exact objective equal to the linear chord
--         Phi_{r1} + [r1*r2*(n-1)*(n-2) / (2*(n-r1)*(n-r2))] * (lambda - lambda_{r1}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SetColoringErdosGyarfasSharp.moon_moser_divisor_convex_chord_upper_bound` from `lean/SetColoringErdosGyarfasSharpComplete.lean` (`ARR-2026-7XGSB2R0M69XZARR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^", AIRR.SCIENCE record ARR-2026-7XGSB2R0M69XZARR, https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/ — lean/SetColoringErdosGyarfasSharpComplete.lean#L2297-L2376

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem SetColoringErdosGyarfasSharp.moon_moser_divisor_convex_chord_upper_bound
    (n r1 r2 k1 k2 : Nat) (hr1 : 2 ≤ r1) (hr12 : r1 < r2) (hk2 : 2 ≤ k2)
    (hn1 : n = r1 * k1) (hn2 : n = r2 * k2)
    (lamNum lamDen : Int) (hlamD : 0 < lamDen)
    (hlo : (3 * (r1 : Int) * ((n : Int) - 2) - 2 * ((n : Int) - 2 * (r1 : Int))) * lamDen ≤
           lamNum * ((r1 : Int) * ((n : Int) - 2)))
    (hhi : lamNum * ((r2 : Int) * ((n : Int) - 2)) ≤
           (3 * (r2 : Int) * ((n : Int) - 2) - 2 * ((n : Int) - 2 * (r2 : Int))) * lamDen) :
    let N : Int := (n : Int)
    let R1 : Int := (r1 : Int)
    let R2 : Int := (r2 : Int)
    let lam1Num : Int := 3 * R1 * (N - 2) - 2 * (N - 2 * R1)
    let lam1Den : Int := R1 * (N - 2)
    let lam2Num : Int := 3 * R2 * (N - 2) - 2 * (N - 2 * R2)
    let lam2Den : Int := R2 * (N - 2)
    let gapDen : Int := 2 * N * (R2 - R1) * lamDen
    let tNum : Int := R2 * (lamNum * lam1Den - lam1Num * lamDen)
    let oneMinusTNum : Int := R1 * (lam2Num * lamDen - lamNum * lam2Den)
    0 < gapDen ∧ 0 ≤ tNum ∧ 0 ≤ oneMinusTNum ∧
    tNum + oneMinusTNum = gapDen ∧
    -- Exact chord value identity:
    -- (1 - theta) * Phi_r1 + theta * Phi_r2 = Phi_r1 + slope * (lambda - lambda_r1)
    (oneMinusTNum * (R1 * (N - 1) * (N - R2)) + tNum * (R2 * (N - 1) * (N - R1))) =
      gapDen * (R1 * (N - 1) * (N - R2)) + tNum * (N * (N - 1) * (R2 - R1)) := by sorry
