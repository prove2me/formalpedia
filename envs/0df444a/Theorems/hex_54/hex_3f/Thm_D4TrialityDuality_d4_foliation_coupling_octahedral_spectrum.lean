-- Prove2me | Theorems.hex_54.hex_3f.Thm_D4TrialityDuality_d4_foliation_coupling_octahedral_spectrum
-- name    : D4TrialityDuality.d4_foliation_coupling_octahedral_spectrum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:10:38.585318+00:00
-- url     : https://prove2.me/theorems/543f8320-8f9b-5ed3-8dcc-7717a59fa97f
-- title:
--   D4 foliation coupling octahedral spectrum: Theorem 2 (Exact Octahedral K_{2,2,2} Foliation-Coupling Matrix & Spectrum):
-- statement:
--   Theorem 2 (Exact Octahedral K_{2,2,2} Foliation-Coupling Matrix & Spectrum):
--       `M_{ab} = 24` iff `a != b` and `a + b != 5`, else `0` (exact `24 * A(K_{2,2,2})`),
--       with 6 linearly independent eigenvectors certifying exact eigenvalues:
--         - `96` (mult 1, vector `(1,1,1,1,1,1)`),
--         - `0`  (mult 3, vectors `(1,0,0,0,0,-1)`, `(0,1,0,0,-1,0)`, `(0,0,1,-1,0,0)`),
--         - `-48` (mult 2, linearly independent vectors `(1,-1,0,0,-1,1)` and `(1,0,-1,-1,0,1)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `D4TrialityDuality.d4_foliation_coupling_octahedral_spectrum` from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L173-L193

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.d4_foliation_coupling_octahedral_spectrum :
    ((List.range 6).all (fun a =>
      (List.range 6).all (fun b =>
        folCouplingEntry a b == (if a == b || a + b == 5 then 0 else 24)))) = true ∧
    (List.range 6).all (fun a => matMul6 (fun _ => 1) a == 96 * 1) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 0 then 1 else if i == 5 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 1 then 1 else if i == 4 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 2 then 1 else if i == 3 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if i == 0 || i == 5 then 1 else if i == 1 || i == 4 then -1 else 0
      matMul6 v a == -48 * v a) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if i == 0 || i == 5 then 1 else if i == 2 || i == 3 then -1 else 0
      matMul6 v a == -48 * v a) = true := by sorry
