-- Prove2me | Theorems.hex_7e.hex_4b.Thm_BN_Xconfig_unperm
-- name    : BN.Xconfig_unperm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:27:08.331768+00:00
-- url     : https://prove2.me/theorems/7e4b34bb-d47e-529a-81ee-1c04004ea59b
-- title:
--   BN: Xconfig unperm
-- statement:
--   The BN construction uses the Xconfig unperm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L838-L844
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L838-L844

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000

theorem BN.Xconfig_unperm {k p : ℕ} (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    Xconfig s t ρ x =
      (Xconfig (s ∘ σ) (t ∘ σ) ρ x).submatrix (permIdx σ).symm (permIdx σ).symm := by sorry
