-- Prove2me | Theorems.hex_4a.hex_84.Thm_NRR_Config_continuous_smul
-- name    : NRR.Config.continuous_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:17:32.266058+00:00
-- url     : https://prove2.me/theorems/4a8499e6-0dff-5284-bff0-138160c876c7
-- title:
--   Config: continuous smul
-- statement:
--   The `Sₙ`‑action is continuous (by homeomorphisms).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L130-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L130-L131

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.continuous_smul (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Continuous (fun p : Config n => σ • p) := by sorry
