-- Prove2me | Theorems.hex_89.hex_57.Thm_BN_configXstar_succ
-- name    : BN.configXstar_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:31:14.191457+00:00
-- url     : https://prove2.me/theorems/8957d323-fb9f-5f2f-a201-883c6980591c
-- title:
--   BN: config Xstar succ
-- statement:
--   The BN construction uses the config Xstar succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L65-L66
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L65-L66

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

theorem BN.configXstar_succ {n : ℕ} (t : Fin (n + 1) → ℝ) :
    configXstar t = univ.sup' univ_nonempty t + 1 := by sorry
