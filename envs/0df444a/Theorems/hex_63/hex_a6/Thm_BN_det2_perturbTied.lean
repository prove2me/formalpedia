-- Prove2me | Theorems.hex_63.hex_a6.Thm_BN_det2_perturbTied
-- name    : BN.det2_perturbTied
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:38:32.053532+00:00
-- url     : https://prove2.me/theorems/63a631e3-9d9c-557f-ab75-370be5dfcdbd
-- title:
--   BN: det2 perturb Tied
-- statement:
--   The BN construction uses the det2 perturb Tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1051-L1071
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1051-L1071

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

theorem BN.det2_perturbTied {z : n → Fin 2 → ℝ} {i0 : n} {v : Fin 2 → ℝ}
    (hnz0 : z i0 ≠ 0) (hside : ∀ i, 0 ≤ det2 (normalize (z i0)) (z i))
    (hv : det2 (normalize (z i0)) v = 1) {ε : ℝ} (hε : 0 < ε) :
    (∀ i, 0 ≤ det2 (normalize (perturbTied z i0 v ε i0)) (perturbTied z i0 v ε i)) ∧
      (∀ i, det2 (normalize (perturbTied z i0 v ε i0)) (perturbTied z i0 v ε i) = 0 →
        i = i0) := by sorry
