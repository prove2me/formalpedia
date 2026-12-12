-- Prove2me | Theorems.hex_61.hex_4d.Thm_Airr_994VCY_OV100_rank2_pair_cs_amgm_sharp
-- name    : Airr_994VCY.OV100.rank2_pair_cs_amgm_sharp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:23:26.649649+00:00
-- url     : https://prove2.me/theorems/614d275f-d133-5c2e-b606-bd3d9fe179c0
-- title:
--   Rank2 pair cs amgm sharp: Sharp 4-line Plucker-free Cauchy-Schwarz + AM-GM inequality (scaled over Int by D > 0):
-- statement:
--   Sharp 4-line Plucker-free Cauchy-Schwarz + AM-GM inequality (scaled over Int by D > 0):
--       Given 0 <= s <= D, t <= D, 0 <= p, q with D*p <= s*t and D*q <= (D-s)*(D-t),
--       4 * (p * q) <= (D - s) * p + s * q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.rank2_pair_cs_amgm_sharp` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L182-L267

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.rank2_pair_cs_amgm_sharp (D s t p q : Int)
    (hD : 0 < D) (hs0 : 0 ≤ s) (hsD : s ≤ D) (htD : t ≤ D)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp : D * p ≤ s * t) (hq : D * q ≤ (D - s) * (D - t)) :
    4 * (p * q) ≤ (D - s) * p + s * q := by sorry
