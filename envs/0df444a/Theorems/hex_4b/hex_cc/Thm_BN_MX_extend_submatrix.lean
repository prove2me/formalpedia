-- Prove2me | Theorems.hex_4b.hex_cc.Thm_BN_MX_extend_submatrix
-- name    : BN.MX_extend_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:13.839152+00:00
-- url     : https://prove2.me/theorems/4bccc724-c2e9-54e8-be3f-d2db7ea98666
-- title:
--   BN: MX extend submatrix
-- statement:
--   `M` of the enlargement, restricted to original indices, is the original
--   `M` plus a diagonal of order `ε`. (`M` of the large matrix then submatrix is
--   not `M` of the Gram submatrix, because Laplacian edges to `y*` affect
--   diagonals; `continuous_M` would only recover `M` of that submatrix.)
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L365-L379
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L365-L379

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

theorem BN.MX_extend_submatrix (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {ε : ℝ} (hε : 0 < ε) (xstar : ℝ) :
    (M (Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar))).submatrix
        configIdxEmbed configIdxEmbed =
      M (Xconfig s t ρ x) +
        diagonal fun α =>
          if configVec s t ρ x α 0 * xstar + configVec s t ρ x α 1 < 0 then
            ε * (configVec s t ρ x α 0 * xstar + configVec s t ρ x α 1) ^ 2
          else 0 := by sorry
