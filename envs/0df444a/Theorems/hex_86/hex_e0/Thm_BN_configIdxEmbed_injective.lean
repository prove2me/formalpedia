-- Prove2me | Theorems.hex_86.hex_e0.Thm_BN_configIdxEmbed_injective
-- name    : BN.configIdxEmbed_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:42:42.727438+00:00
-- url     : https://prove2.me/theorems/86e04ecf-97ed-5e50-93a1-37810dcaaa29
-- title:
--   BN: config Idx Embed injective
-- statement:
--   The BN construction uses the config Idx Embed injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L164-L168
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L164-L168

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

theorem BN.configIdxEmbed_injective :
    Injective (configIdxEmbed (k := k) (p := p)) := by sorry
