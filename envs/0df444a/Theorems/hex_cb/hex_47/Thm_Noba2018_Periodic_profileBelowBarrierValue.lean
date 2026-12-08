-- Prove2me | Theorems.hex_cb.hex_47.Thm_Noba2018_Periodic_profileBelowBarrierValue
-- name    : Noba2018.Periodic.profileBelowBarrierValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:39:47.540016+00:00
-- url     : https://prove2.me/theorems/cb475b2b-d302-5070-afe9-50dfdd8a896d
-- title:
--   profile Below Barrier Value
-- statement:
--   profile Below Barrier Value for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_5c.hex_74.Thm_Noba2018_Periodic_wbarNonpositive

open Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.profileBelowBarrierValue (W V : ℝ → ℝ) (r C b x : ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hx : x ≤ b) :
    r*(W x+r*Noba2018.Periodic.convolution W V b x-r*W b*Wbar V (x-b))/C-
      r*Wdouble V (x-b) = r*W x/C := by sorry
