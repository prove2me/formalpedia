-- Prove2me | Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
-- name    : BN.configExtendx_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:07:04.797418+00:00
-- url     : https://prove2.me/theorems/7d484477-892b-5acc-9e45-85a4478f1d70
-- title:
--   BN: config Extendx cast Succ
-- statement:
--   The BN construction uses the config Extendx cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L107-L109
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L107-L109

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

theorem BN.configExtendx_castSucc (x : Fin p → ℝ) (xstar : ℝ) (j : Fin p) :
    configExtendx x xstar j.castSucc = x j := by sorry
