-- Prove2me | Theorems.hex_86.hex_16.Thm_SpatialZ2GibbsBridgeV2_cert_odd_N_counterexample_rational
-- name    : SpatialZ2GibbsBridgeV2.cert_odd_N_counterexample_rational
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:50:31.079129+00:00
-- url     : https://prove2.me/theorems/86168307-368e-5233-aadd-ab893c7f0075
-- title:
--   Cert odd N counterexample rational: Cert C2: Concrete N=1 odd-parity denominator amplification (`> 250.375x` at `delta=10^-3`) vs `N=2` compliance
-- statement:
--   Cert C2: Concrete N=1 odd-parity denominator amplification (`> 250.375x` at `delta=10^-3`) vs `N=2` compliance.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialZ2GibbsBridgeV2.cert_odd_N_counterexample_rational` from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L1545-L1561

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.cert_odd_N_counterexample_rational :
    let epsDen : Int := 1000000
    let deltaDen : Int := 1000
    let K := oddWitnessKernel 1 epsDen
    let s := oddWitnessDressing 1 deltaDen
    let A := oddWitnessObs 1 deltaDen
    let u := mulVec s A
    let c0Sq : Int := (1 + deltaDen) * (1 + deltaDen)
    let z1 := dot 2 s (matPowVec 2 K 1 s)
    let z2 := dot 2 s (matPowVec 2 K 2 s)
    let negE1Num := -(dot 2 u (matPowVec 2 K 1 u))
    (1000 * epsDen * c0Sq > 250375 * 2 * z1) ∧
    (1000 * epsDen * c0Sq < 250376 * 2 * z1) ∧
    (negE1Num > 0) ∧
    (2 * z2 ≥ c0Sq * epsDen * epsDen) := by sorry
