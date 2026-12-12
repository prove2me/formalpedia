-- Prove2me | Theorems.hex_d9.hex_bc.Thm_Airr_994VCY_OV100_five_vec_Pdiag_concave_min
-- name    : Airr_994VCY.OV100.five_vec_Pdiag_concave_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:22:56.761895+00:00
-- url     : https://prove2.me/theorems/d9bcdab5-3cd2-5d7f-a116-5ec266211963
-- title:
--   Five vec Pdiag concave min: Strict concavity of P_diag(A) = (-150*A^2 + 155*A - 18)/90:
-- statement:
--   Strict concavity of P_diag(A) = (-150*A^2 + 155*A - 18)/90:
--       for any a <= x <= b, P_diag(x) >= min(P_diag(a), P_diag(b)) (cleared denominator D > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_994VCY.OV100.five_vec_Pdiag_concave_min` from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` (`ARR-2026-5PAZ6KP6JP994VCY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean#L747-L818

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem Airr_994VCY.OV100.five_vec_Pdiag_concave_min (D a x b : Int) (hax : a ≤ x) (hxb : x ≤ b) :
    let f (z : Int) := -150 * z * z + 155 * z * D - 18 * D * D
    (b - a) * f x = (b - x) * f a + (x - a) * f b + 150 * ((b - a) * ((x - a) * (b - x))) ∧
    ((f a ≤ f b → f a ≤ f x) ∧ (f b ≤ f a → f b ≤ f x)) := by sorry
