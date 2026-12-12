-- Prove2me | Theorems.hex_76.hex_54.Thm_Airr_994VCY_OV100_centered3_cubic_discriminant_nonneg
-- name    : Airr_994VCY.OV100.centered3_cubic_discriminant_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:23:56.392868+00:00
-- url     : https://prove2.me/theorems/7654e68e-9fe2-534a-a936-0872c85b16d9
-- title:
--   Centered3 cubic discriminant nonneg: Exact 3-variable cubic discriminant identity: for z1 + z2 + z3 = 0 and V = z1^2 + z2^2 + z3^2,
-- statement:
--   Exact 3-variable cubic discriminant identity: for z1 + z2 + z3 = 0 and V = z1^2 + z2^2 + z3^2,
--       V^3 - 54 * (z1 * z2 * z3)^2 = 2 * ((z1 - z2) * (z2 - z3) * (z3 - z1))^2 >= 0,
--       certifying |z1 * z2 * z3| <= V^{3/2} / (3*sqrt(6)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.centered3_cubic_discriminant_nonneg` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L640-L663

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.centered3_cubic_discriminant_nonneg (z1 z2 z3 : Int) (hsum : z1 + z2 + z3 = 0) :
    let V := z1 * z1 + z2 * z2 + z3 * z3
    let D := (z1 - z2) * (z2 - z3) * (z3 - z1)
    V * V * V - 54 * ((z1 * z2 * z3) * (z1 * z2 * z3)) = 2 * (D * D) ∧
    54 * ((z1 * z2 * z3) * (z1 * z2 * z3)) ≤ V * V * V := by sorry
