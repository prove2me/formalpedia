-- Prove2me | Theorems.hex_64.hex_5b.Thm_NRR_Config_relabel_eq_self_imp
-- name    : NRR.Config.relabel_eq_self_imp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:20:57.062544+00:00
-- url     : https://prove2.me/theorems/645b621f-2d24-59b4-98d8-c445f7b6f517
-- title:
--   Config: relabel eq self imp
-- statement:
--   **Freeness of relabelling.** If relabelling a configuration by `σ` leaves it unchanged,
--   then `σ` is the identity permutation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L98-L108
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L98-L108

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.relabel_eq_self_imp {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n)
    (h : Config.relabel σ s = s) : σ = 1 := by sorry
