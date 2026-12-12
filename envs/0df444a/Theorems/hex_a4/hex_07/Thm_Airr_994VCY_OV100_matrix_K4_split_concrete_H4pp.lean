-- Prove2me | Theorems.hex_a4.hex_07.Thm_Airr_994VCY_OV100_matrix_K4_split_concrete_H4pp
-- name    : Airr_994VCY.OV100.matrix_K4_split_concrete_H4pp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:21:31.52919+00:00
-- url     : https://prove2.me/theorems/a4074196-f0fc-5e97-a3ae-c41cca55fda4
-- title:
--   Matrix K4 split concrete H4pp: Matrix-level verification of K_4(Y4) = 2*sum_{I in P_2} det(Y4[I])det(Y4[I^c]) - 2*Phi_2(Y4)
-- statement:
--   Matrix-level verification of K_4(Y4) = 2*sum_{I in P_2} det(Y4[I])det(Y4[I^c]) - 2*Phi_2(Y4)
--       directly via 24-permutation immanant evaluation on complex Hermitian Y4 in H_4^{++}(Z[i]).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.matrix_K4_split_concrete_H4pp` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L168-L180

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.matrix_K4_split_concrete_H4pp :
    let d22 := immanant4 Y4_mat chi22
    let phi2 := immanant4 Y4_mat chi211
    let dt := immanant4 Y4_mat chi1111
    let K4 := GInt.add (GInt.sub d22 phi2) dt
    let pairSum := GInt.add
      (GInt.add (GInt.mul (det2G Y4_mat 0 1) (det2G Y4_mat 2 3))
                (GInt.mul (det2G Y4_mat 0 2) (det2G Y4_mat 1 3)))
      (GInt.mul (det2G Y4_mat 0 3) (det2G Y4_mat 1 2))
    K4 = GInt.sub (GInt.scale 2 pairSum) (GInt.scale 2 phi2) ∧ K4.im = 0 ∧ dt.re > 0 := by sorry
