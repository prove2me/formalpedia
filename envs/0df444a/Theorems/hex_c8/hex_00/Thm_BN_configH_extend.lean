-- Prove2me | Theorems.hex_c8.hex_00.Thm_BN_configH_extend
-- name    : BN.configH_extend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:45:39.46614+00:00
-- url     : https://prove2.me/theorems/c800f4fc-378f-5d7d-874f-1550ed24822c
-- title:
--   BN: config H extend
-- statement:
--   The BN construction uses the config H extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L218-L224
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L218-L224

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

theorem BN.configH_extend (t : Fin k → ℝ) (ρ x : Fin p → ℝ) (ε xstar : ℝ)
    (i : Fin k) :
    configH t (configExtendρ ρ ε) (configExtendx x xstar) i =
      configH t ρ x i + ε * (max (xstar - t i) 0) ^ 2 := by sorry
