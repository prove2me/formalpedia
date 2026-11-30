-- Prove2me | Theorems.hex_da.hex_4a.Thm_BN_tendsto_MX_extend_submatrix_configXstar
-- name    : BN.tendsto_MX_extend_submatrix_configXstar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:46.436635+00:00
-- url     : https://prove2.me/theorems/da4a1b09-df0a-5dc3-87ed-f1ad4075d419
-- title:
--   BN: tendsto MX extend submatrix config Xstar
-- statement:
--   The BN construction uses the tendsto MX extend submatrix config Xstar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L422-L429
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L422-L429

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.tendsto_MX_extend_submatrix_configXstar (s t : Fin k → ℝ)
    (ρ x : Fin p → ℝ) :
    Tendsto (fun ε : ℝ =>
        (M (Xconfig s t (configExtendρ ρ ε)
            (configExtendx x (configXstar t)))).submatrix
          configIdxEmbed configIdxEmbed)
      (𝓝[>] 0) (𝓝 (M (Xconfig s t ρ x))) := by sorry
