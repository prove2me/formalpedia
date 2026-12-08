-- Prove2me | Theorems.hex_71.hex_73.Thm_Noba2018_Periodic_stieltjesDifferenceKernel
-- name    : Noba2018.Periodic.stieltjesDifferenceKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:43:26.236473+00:00
-- url     : https://prove2.me/theorems/7173b56e-45d7-5ead-ac15-94e77669c0ff
-- title:
--   Stieltjes difference kernel
-- statement:
--   Transform the compact Stieltjes difference kernel to the positive real half-line.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib

open Set
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.stieltjesDifferenceKernel (α z u : ℝ) (hα : 0 < α) (hz : 0 < z) (hne : z ≠ α)
    (hu : u ∈ Icc (0:ℝ) 1) :
    (1/(1+(z-1)*u)-1/(1+(α-1)*u))/(z-α) =
      if u = 0 then 0 else -(1/(1+(α-1)*u))/(z+(1-u)/u) := by sorry
