-- Prove2me | Theorems.hex_9b.hex_38.Thm_P2M_BN_config__extend_configXstar_pos_4b081c899dcb
-- name    : P2M_BN_config__extend_configXstar_pos_4b081c899dcb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:23.716726+00:00
-- url     : https://prove2.me/theorems/9b385d6e-8e2c-5057-a40b-cf5c23f073bf
-- title:
--   P2 M BN config  extend config Xstar pos 4b081c899dcb: P2 M BN config  extend config Xstar pos 4b081c899dcb
-- statement:
--   The P2 M BN config  extend config Xstar pos 4b081c899dcb construction uses the P2 M BN config  extend config Xstar pos 4b081c899dcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L257-L261
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L257-L261

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem P2M_BN_config__extend_configXstar_pos_4b081c899dcb [NeZero k] (s t : Fin k → ℝ)
    {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j) (x : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    {ε : ℝ} (hε : 0 < ε) :
    0 < configγ s t (configExtendρ ρ ε) (configExtendx x (configXstar t)) := by sorry

alias «BN».«configγ_extend_configXstar_pos» := P2M_BN_config__extend_configXstar_pos_4b081c899dcb
