-- Prove2me | Theorems.hex_62.hex_d2.Thm_SymQStab_Half_Certificate_NewtonProfile_6
-- name    : SymQStab.Half.Certificate.NewtonProfile_6
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T22:34:51.710882+00:00
-- url     : https://prove2.me/theorems/62d2bc28-36e4-5acd-a0a3-78a282320e41
-- title:
--   Newton validity on the Gaussian profile collar
-- statement:
--   Newton validity on the Gaussian profile collar. These estimates form the analytic part of the soundness proof for the certified Gaussian-profile evaluator used in the compact high-correlation comparison.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Profile/NewtonOk.lean#L2239-L2944

import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases
import Definitions.hex_69.hex_8a.Def_YuHalf_Profile_NewtonFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

theorem SymQStab.Half.Certificate.NewtonProfile_6 :
    (∀ {a b : B} (haR : a.R = 0) (hbR : b.R = 0), (B.max a b).ok = band a.ok b.ok ∧
    (B.max a b).R = 2 ∧
    (B.max a b).mid = max a.mid b.mid) ∧
    (∀ {a b : B} (haR : a.R = 0) (hbR : b.R = 0), (B.min a b).ok = band a.ok b.ok ∧
    (B.min a b).R = 2 ∧
    (B.min a b).mid = min a.mid b.mid) ∧
    (∀ {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96), (YValLeft p).ok = true ∧ B.invV (YValLeft p) = true) := by sorry
