-- Prove2me | Theorems.hex_c1.hex_6d.Thm_NRR_Config_continuous_relabel
-- name    : NRR.Config.continuous_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:33:19.815103+00:00
-- url     : https://prove2.me/theorems/c16dcafd-6331-5f3f-b4c6-f62b231db26c
-- title:
--   Config: continuous relabel
-- statement:
--   Relabelling is continuous for the topology induced by the point map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L91-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L91-L94

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.continuous_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous fun s : Config n => relabel σ s := by sorry
