-- Prove2me | Theorems.hex_be.hex_ea.Thm_SymQStab_Half_Certificate_NewtonProfile_2
-- name    : SymQStab.Half.Certificate.NewtonProfile_2
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:21:36.216482+00:00
-- url     : https://prove2.me/theorems/beea770c-5552-550e-812e-5da73c83f9d8
-- title:
--   Outward-rounded exponential and error-integral estimates
-- statement:
--   Outward-rounded exponential and error-integral estimates. These estimates form the analytic part of the soundness proof for the certified Gaussian-profile evaluator used in the compact high-correlation comparison.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Profile/NewtonOk.lean#L612-L1111

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

theorem SymQStab.Half.Certificate.NewtonProfile_2 :
    (∀ (m1 : ℕ) (hm : 3 ≤ m1), (2 * m1 - 1) * 21 ≤ 5 * ((2 * m1 + 1) * m1)) ∧
    (∀ {uB : B} {u : ℝ}
    (hok : uB.ok = true) (hu : Bmem uB u)
    (hlb : 0 ≤ uB.lbOf) (hub : uB.ubOf ≤ 4) (hrad : uB.rad ≤ 1 / 2 ^ 30), (expNeg32 uB).ok = true ∧
    (expNeg32 uB).rad ≤ 2 ^ 46 / 2 ^ 96 + 2 ^ 24 * uB.rad + 2 ^ 30 / 2 ^ 96) ∧
    (∀ {eB : B}
    (hok : eB.ok = true) (hR : eB.R = 0)
    (he_lo : 1 / 4 ≤ eB.mid) (he_hi : eB.mid ≤ 195 / 100), (erfInt32 eB).ok = true ∧ (erfInt32 eB).rad ≤ 3 / 2 ^ 51) := by sorry
