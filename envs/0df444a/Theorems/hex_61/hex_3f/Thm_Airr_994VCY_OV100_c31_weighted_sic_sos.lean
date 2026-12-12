-- Prove2me | Theorems.hex_61.hex_3f.Thm_Airr_994VCY_OV100_c31_weighted_sic_sos
-- name    : Airr_994VCY.OV100.c31_weighted_sic_sos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:23:45.030454+00:00
-- url     : https://prove2.me/theorems/613f1c45-6913-5084-b7db-cf61db8174c2
-- title:
--   C31 weighted sic sos: Proposition 3.3(ii): Arbitrary diagonal weights (d1,d2,d3,d4 >= 0) on the qubit SIC-POVM
-- statement:
--   Proposition 3.3(ii): Arbitrary diagonal weights (d1,d2,d3,d4 >= 0) on the qubit SIC-POVM
--       satisfy the exact 6-term SOS identity
--         2*(e2*e3 - 6*e1*e4) = sum_{{i,j}} d_k d_l (d_k + d_l) (d_i - d_j)^2 >= 0,
--       with equality iff d1 = d2 = d3 = d4 or at least two of d1, d2, d3, d4 vanish
--       (equivalently, at most two d_i are nonzero).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.c31_weighted_sic_sos` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L455-L588

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.c31_weighted_sic_sos (d1 d2 d3 d4 : Int)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4) :
    let e1 := d1 + d2 + d3 + d4
    let e2 := d1 * d2 + d1 * d3 + d1 * d4 + d2 * d3 + d2 * d4 + d3 * d4
    let e3 := d1 * d2 * d3 + d1 * d2 * d4 + d1 * d3 * d4 + d2 * d3 * d4
    let e4 := d1 * d2 * d3 * d4
    let sos :=
      d3 * d4 * (d3 + d4) * ((d1 - d2) * (d1 - d2)) +
      d2 * d4 * (d2 + d4) * ((d1 - d3) * (d1 - d3)) +
      d2 * d3 * (d2 + d3) * ((d1 - d4) * (d1 - d4)) +
      d1 * d4 * (d1 + d4) * ((d2 - d3) * (d2 - d3)) +
      d1 * d3 * (d1 + d3) * ((d2 - d4) * (d2 - d4)) +
      d1 * d2 * (d1 + d2) * ((d3 - d4) * (d3 - d4))
    2 * (e2 * e3 - 6 * (e1 * e4)) = sos ∧
    0 ≤ e2 * e3 - 6 * (e1 * e4) ∧
    (e2 * e3 - 6 * (e1 * e4) = 0 ↔
      (d1 = d2 ∧ d2 = d3 ∧ d3 = d4) ∨
      (d1 = 0 ∧ d2 = 0) ∨ (d1 = 0 ∧ d3 = 0) ∨ (d1 = 0 ∧ d4 = 0) ∨
      (d2 = 0 ∧ d3 = 0) ∨ (d2 = 0 ∧ d4 = 0) ∨ (d3 = 0 ∧ d4 = 0)) := by sorry
