-- Prove2me | Theorems.hex_bf.hex_68.Thm_HodgeComputer_DiagonalPermutation_HexD6Zero
-- name    : HodgeComputer.DiagonalPermutation.HexD6Zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T11:31:19.576482+00:00
-- url     : https://prove2.me/theorems/bf68e9e1-14c5-5351-be85-cd0450d98ea7
-- title:
--   Diagonal-permutation hex identity: D6 = 0
-- statement:
--   The integer defect polynomial D6 = (Rz - Fz * Qz) - Rzr of the DiagonalPermutation hex identity vanishes: D6 = 0. The proof is the Kronecker-grid discharge: the packed polynomial PD6 respects its bounds and vanishes at all 93 grid points, so the platform Kronecker grid lemma forces PD6 = 0, and hence D6 = 0 by injectivity of the packing.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Theorems.hex_b5.hex_4e.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceA1
import Theorems.hex_21.hex_97.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceA2
import Theorems.hex_49.hex_95.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceB1
import Theorems.hex_0f.hex_01.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceB2
import Theorems.hex_88.hex_90.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceC1
import Theorems.hex_4b.hex_9a.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceC2
import Theorems.hex_46.hex_3d.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceD1
import Theorems.hex_72.hex_7a.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceD2
import Theorems.hex_c1.hex_46.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceD3a
import Theorems.hex_dd.hex_de.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceD3b
import Theorems.hex_26.hex_0f.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceE1
import Theorems.hex_00.hex_9e.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceE2
import Theorems.hex_1e.hex_8c.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceE3
import Theorems.hex_c1.hex_55.Thm_HodgeComputer_DiagonalPermutation_HexD6HevSliceE4
import Theorems.hex_31.hex_c2.Thm_HodgeComputer_Formal_KroneckerCheck_mvPoly3_eq_zero_of_kronecker_grid
import Mathlib.Tactic
set_option autoImplicit false
open MvPolynomial PolynomialEncoding.KroneckerCheck

theorem HodgeComputer.DiagonalPermutation.HexD6Zero : D6 = 0 := by sorry
