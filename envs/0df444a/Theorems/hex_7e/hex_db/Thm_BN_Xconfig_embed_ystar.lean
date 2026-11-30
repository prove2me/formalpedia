-- Prove2me | Theorems.hex_7e.hex_db.Thm_BN_Xconfig_embed_ystar
-- name    : BN.Xconfig_embed_ystar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:44:02.431055+00:00
-- url     : https://prove2.me/theorems/7edb8bd3-fa23-4af0-9584-f094da2f51e3
-- title:
--   BN: Xconfig embed ystar
-- statement:
--   The BN construction uses the Xconfig embed ystar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L206-L214
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L206-L214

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

theorem BN.Xconfig_embed_ystar (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (ε xstar : ℝ)
    (α : ConfigIdx k p) :
    Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar)
        (configIdxEmbed α) (idxY (Fin.last p)) =
      Real.sqrt ε *
        (configVec s t ρ x α 0 * xstar + configVec s t ρ x α 1) := by sorry
