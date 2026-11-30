-- Prove2me | Theorems.hex_9f.hex_64.Thm_AaronsonAmbainis_Bridge_hasDegreeLE_mono
-- name    : AaronsonAmbainis.Bridge.hasDegreeLE_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T22:49:17.17796+00:00
-- url     : https://prove2.me/theorems/9f6446ae-d9be-4f24-9f2c-c407edd1bee1
-- title:
--   Bridge: has Degree LE mono
-- statement:
--   Monotonicity of `HasDegreeLE` in the degree.
--
--   Source: https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/Bridge/Basic.lean#L88-L91
-- source:
--   https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/Bridge/Basic.lean#L88-L91

import Definitions.hex_a1.hex_fe.Def_AaronsonAmbainis_Statements
import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem AaronsonAmbainis.Bridge.hasDegreeLE_mono {f : Cube ι → ℝ} {d d' : ℕ} (h : HasDegreeLE f d) (hdd : d ≤ d') :
    HasDegreeLE f d' := by sorry
