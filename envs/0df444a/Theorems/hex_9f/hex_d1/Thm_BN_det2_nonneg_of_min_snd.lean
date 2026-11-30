-- Prove2me | Theorems.hex_9f.hex_d1.Thm_BN_det2_nonneg_of_min_snd
-- name    : BN.det2_nonneg_of_min_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:52:42.59416+00:00
-- url     : https://prove2.me/theorems/9fd13532-c50b-5127-ba3d-b71e23ae1e87
-- title:
--   BN: det2 nonneg of min snd
-- statement:
--   If `α` is a right-half-plane unit vector of minimal second coordinate, then
--   every other such unit vector `γ` is counterclockwise from `α`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L141-L163
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L141-L163

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.det2_nonneg_of_min_snd {α γ : Fin 2 → ℝ}
    (hα : α ⬝ᵥ α = 1) (hγ : γ ⬝ᵥ γ = 1)
    (hα0 : 0 ≤ α 0) (hγ0 : 0 ≤ γ 0) (hmin : α 1 ≤ γ 1) :
    0 ≤ det2 α γ := by sorry
