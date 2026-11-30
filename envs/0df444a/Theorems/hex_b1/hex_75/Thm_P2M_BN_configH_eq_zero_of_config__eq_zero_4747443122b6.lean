-- Prove2me | Theorems.hex_b1.hex_75.Thm_P2M_BN_configH_eq_zero_of_config__eq_zero_4747443122b6
-- name    : P2M_BN_configH_eq_zero_of_config__eq_zero_4747443122b6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:52:58.875407+00:00
-- url     : https://prove2.me/theorems/b175e49d-efba-597b-831f-98d321ca32f0
-- title:
--   P2 M BN config H eq zero of config  eq zero 4747443122b6: P2 M BN config H eq zero of config  eq zero 4747443122b6
-- statement:
--   Original `γ = 0` forces each summand `s i * H i / d i` to vanish.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L40-L53
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L40-L53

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

theorem P2M_BN_configH_eq_zero_of_config__eq_zero_4747443122b6 {s t : Fin k → ℝ} {ρ x : Fin p → ℝ}
    (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : configγ s t ρ x = 0) (i : Fin k) :
    configH t ρ x i = 0 := by sorry

alias «BN».«configH_eq_zero_of_configγ_eq_zero» := P2M_BN_configH_eq_zero_of_config__eq_zero_4747443122b6
