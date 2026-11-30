-- Prove2me | Theorems.hex_6c.hex_71.Thm_BN_MX_extend_submatrix_diag_add
-- name    : BN.MX_extend_submatrix_diag_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:49:29.942155+00:00
-- url     : https://prove2.me/theorems/6c71a9f7-7d24-5348-b4fd-d2df483ef49e
-- title:
--   BN: MX extend submatrix diag add
-- statement:
--   Diagonals pick up one extra Laplacian weight from the edge to `y*`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L287-L332
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean#L287-L332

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

theorem BN.MX_extend_submatrix_diag_add (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (ε xstar : ℝ) (α : ConfigIdx k p) :
    M (Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar))
        (configIdxEmbed α) (configIdxEmbed α) =
      M (Xconfig s t ρ x) α α +
        if Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar)
            (configIdxEmbed α) (idxY (Fin.last p)) < 0 then
          Xconfig s t (configExtendρ ρ ε) (configExtendx x xstar)
            (configIdxEmbed α) (idxY (Fin.last p)) ^ 2
        else 0 := by sorry
