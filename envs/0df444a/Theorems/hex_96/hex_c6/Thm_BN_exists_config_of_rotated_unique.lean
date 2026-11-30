-- Prove2me | Theorems.hex_96.hex_c6.Thm_BN_exists_config_of_rotated_unique
-- name    : BN.exists_config_of_rotated_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:23:26.67762+00:00
-- url     : https://prove2.me/theorems/96c62802-cdaf-50a0-ab2a-226ad0413bd5
-- title:
--   BN: exists config of rotated unique
-- statement:
--   **HP02**, rotated frame: unique contact `z i0 = (1,0)`, all other vectors
--   strictly above the axis, and at least one left vector. The data match MX06.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L632-L720
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L632-L720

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
set_option maxHeartbeats 400000

theorem BN.exists_config_of_rotated_unique (z : n → Fin 2 → ℝ) (i0 : n)
    (hz0 : z i0 = z0) (hup : ∀ i, i ≠ i0 → 0 < z i 1)
    (hleft : ∃ i, z i 0 < 0) :
    ∃ (k p : ℕ) (_ : 0 < k) (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
      (e : n ≃ ConfigIdx k p),
      (∀ i, 0 < s i) ∧ (∀ i, 0 < t i) ∧ (∀ j, 0 < ρ j) ∧ (∀ j, 0 ≤ x j) ∧
        ∀ i, z i = configVec s t ρ x (e i) := by sorry
