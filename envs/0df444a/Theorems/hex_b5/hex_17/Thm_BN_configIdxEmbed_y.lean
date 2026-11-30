-- Prove2me | Theorems.hex_b5.hex_17.Thm_BN_configIdxEmbed_y
-- name    : BN.configIdxEmbed_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:42:00.224572+00:00
-- url     : https://prove2.me/theorems/b517ed0d-bc41-53a0-a3d9-b780346a3412
-- title:
--   BN: config Idx Embed y
-- statement:
--   The BN construction uses the config Idx Embed y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L146-L148
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L146-L148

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

theorem BN.configIdxEmbed_y (j : Fin p) :
    configIdxEmbed (idxY (k := k) j) = idxY (k := k) j.castSucc := by sorry
