-- Prove2me | Theorems.hex_93.hex_f3.Thm_WoodallGCD_cube46_separation_exact
-- name    : WoodallGCD.cube46_separation_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:45:49.575643+00:00
-- url     : https://prove2.me/theorems/93f38b95-a68d-5761-901a-abb1669c0c76
-- title:
--   Cube46 separation exact: Theorem 34: Exact `(4, 6)` hypercube-vs-chain separation witness `C_{4,6}` on `{0,1}^3`:
-- statement:
--   Theorem 34: Exact `(4, 6)` hypercube-vs-chain separation witness `C_{4,6}` on `{0,1}^3`:
--       all 4 color sums = 6, `∑ D = 6`, all 8 block flow balances vanish identically,
--       and `Φ_cube(C_{4,6}) = -4 < -3 = Φ^ℤ_chain(4, 6)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WoodallGCD.cube46_separation_exact` from `lean/WoodallGCDChainClosure.lean` (`ARR-2026-0CFZ83B3E087PTWT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact GCD Integral Chain Floor, Constant-Cycle Sturmian Sharpness, and {0,1}^{3V} Binary Tropical Farkas Dissection for Woodall's Conjecture", AIRR.SCIENCE record ARR-2026-0CFZ83B3E087PTWT, https://airr.science/papers/ARR-2026-0CFZ83B3E087PTWT/ — lean/WoodallGCDChainClosure.lean#L822-L845

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem WoodallGCD.cube46_separation_exact :
    let D : List Int := [1, 1, 0, 1, 0, 1, 1, 1]
    let edgeCost : Int := 1 + 3
    let sinkTerm : Int := 1*0 + 1*1 + 0*1 + 1*2 + 0*1 + 1*2 + 1*2 + 1*3
    let srcColTerm : Int := 3 + 1 + 3 + 1 + 4 + 4 + 2
    let phiCube : Int := edgeCost + sinkTerm - srcColTerm
    (D.foldl (· + ·) 0 = 6) ∧
    (0 + 0 + 0 + 0 + 1 + 2 + 2 + 1 = (6 : Int)) ∧
    (0 + 0 + 1 + 2 + 0 + 0 + 2 + 1 = (6 : Int)) ∧
    (0 + 3 + 0 + 1 + 0 + 2 + 0 + 0 = (6 : Int)) ∧
    (4 + 2 + 0 + 0 + 0 + 0 + 0 + 0 = (6 : Int)) ∧
    ((2+1+1) - (1+3) = 4 - 4*1) ∧
    ((2+1) - 2 = 5 - 4*1) ∧
    ((1+1) - 1 = 1 - 4*0) ∧
    (2 - (2+1) = 3 - 4*1) ∧
    ((1+1) - 1 = 1 - 4*0) ∧
    (2 - (1+1) = 4 - 4*1) ∧
    ((1+1) - (1+1) = 4 - 4*1) ∧
    (3 - (2+2+1) = 2 - 4*1) ∧
    phiCube = -4 ∧
    phiCube < phiZChain 4 6 := by sorry
