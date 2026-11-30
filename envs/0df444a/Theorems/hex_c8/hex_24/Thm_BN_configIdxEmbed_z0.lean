-- Prove2me | Theorems.hex_c8.hex_24.Thm_BN_configIdxEmbed_z0
-- name    : BN.configIdxEmbed_z0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:40:47.50447+00:00
-- url     : https://prove2.me/theorems/c8247cce-9ea4-55b1-a452-f92061d86998
-- title:
--   BN: config Idx Embed z0
-- statement:
--   The BN construction uses the config Idx Embed z0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L138-L140
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L138-L140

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

theorem BN.configIdxEmbed_z0 :
    configIdxEmbed (idxZ0 : ConfigIdx k p) = (idxZ0 : ConfigIdx k (p + 1)) := by sorry
