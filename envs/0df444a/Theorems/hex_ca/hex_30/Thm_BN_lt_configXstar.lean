-- Prove2me | Theorems.hex_ca.hex_30.Thm_BN_lt_configXstar
-- name    : BN.lt_configXstar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:31:44.937347+00:00
-- url     : https://prove2.me/theorems/ca30d5ba-946f-5a97-8938-50772a62dcf2
-- title:
--   BN: lt config Xstar
-- statement:
--   The BN construction uses the lt config Xstar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L79-L87
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L79-L87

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

theorem BN.lt_configXstar (t : Fin k → ℝ) (i : Fin k) : t i < configXstar t := by sorry
