-- Prove2me | Theorems.hex_d2.hex_e7.Thm_Airr_994VCY_OV100_centered3_p4_exact
-- name    : Airr_994VCY.OV100.centered3_p4_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:33.358217+00:00
-- url     : https://prove2.me/theorems/d2e76d63-76be-5038-a0bd-26948e6b489b
-- title:
--   Centered3 p4 exact: Exact 3-variable centered quartic identity: for z1 + z2 + z3 = 0,
-- statement:
--   Exact 3-variable centered quartic identity: for z1 + z2 + z3 = 0,
--       2 * (z1^4 + z2^4 + z3^4) = (z1^2 + z2^2 + z3^2)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.centered3_p4_exact` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L627-L638

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.centered3_p4_exact (z1 z2 z3 : Int) (hsum : z1 + z2 + z3 = 0) :
    2 * (z1 * z1 * z1 * z1 + z2 * z2 * z2 * z2 + z3 * z3 * z3 * z3) =
    (z1 * z1 + z2 * z2 + z3 * z3) * (z1 * z1 + z2 * z2 + z3 * z3) := by sorry
