-- Prove2me | Theorems.hex_52.hex_e1.Thm_NRR_Config_relabel_eq_self_iff
-- name    : NRR.Config.relabel_eq_self_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:41.09366+00:00
-- url     : https://prove2.me/theorems/52e1481b-e819-526a-8543-b1ae29f599d9
-- title:
--   Config: relabel eq self iff
-- statement:
--   **Freeness of relabelling, biconditional form.** Relabelling a configuration by `σ` leaves
--   it unchanged iff `σ` is the identity permutation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L112-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConfigurationSpace.lean#L112-L117

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
set_option autoImplicit true
open NRR
open NRR
open NRR.Config

theorem NRR.Config.relabel_eq_self_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Config n) :
    Config.relabel σ s = s ↔ σ = 1 := by sorry
