-- Prove2me | Theorems.hex_d1.hex_09.Thm_Airr_994VCY_OV100_c31_bloch_polynomial_exact
-- name    : Airr_994VCY.OV100.c31_bloch_polynomial_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:03.604475+00:00
-- url     : https://prove2.me/theorems/d1096d33-a850-5ba5-b86b-44710f98d15e
-- title:
--   C31 bloch polynomial exact: Exact reduction from C_2^{(3,1)} = C_2^{(Phi_2)} + e2*S - 4*Phi_3 to the Bloch polynomial
-- statement:
--   Exact reduction from C_2^{(3,1)} = C_2^{(Phi_2)} + e2*S - 4*Phi_3 to the Bloch polynomial.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.c31_bloch_polynomial_exact` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L392-L403

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.c31_bloch_polynomial_exact (D12 D14 trQ2 sQs : Int) (hD14 : D14 = D12 * D12) :
    12 * ((16 - D12) * (8 + D12)) -
    4 * (264 - 12 * D12 - (8 - 16 * D12 + 3 * D14 + 6 * trQ2 - 12 * sQs)) -
    2 * ((16 - D12) * (16 - D12)) =
    144 * D12 - 2 * D14 + 24 * trQ2 - 48 * sQs := by sorry
