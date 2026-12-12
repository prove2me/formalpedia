-- Prove2me | Theorems.hex_7a.hex_a6.Thm_Airr_994VCY_OV100_rank2_c22_half_equiv
-- name    : Airr_994VCY.OV100.rank2_c22_half_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:21:42.735681+00:00
-- url     : https://prove2.me/theorems/7aa6ecd9-2190-52a6-b1e6-3a60a3f82d05
-- title:
--   Rank2 c22 half equiv: Equivalent rank-2 dominance: C_2^{(Phi_2)} >= 2*e1*K_4 <=> 2*C_2^{(2,2)} >= C_2^{(Phi_2)}
-- statement:
--   Equivalent rank-2 dominance: C_2^{(Phi_2)} >= 2*e1*K_4 <=> 2*C_2^{(2,2)} >= C_2^{(Phi_2)}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.rank2_c22_half_equiv` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L269-L272

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.rank2_c22_half_equiv (cphi e1K4 : Int) :
    2 * e1K4 ≤ cphi ↔ cphi ≤ 2 * (cphi - e1K4) := by sorry
