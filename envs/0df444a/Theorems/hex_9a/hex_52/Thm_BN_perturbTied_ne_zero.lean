-- Prove2me | Theorems.hex_9a.hex_52.Thm_BN_perturbTied_ne_zero
-- name    : BN.perturbTied_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:36:35.663275+00:00
-- url     : https://prove2.me/theorems/9a523a87-9acb-5ff9-b023-4e8bdbe552ec
-- title:
--   BN: perturb Tied ne zero
-- statement:
--   The BN construction uses the perturb Tied ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1031-L1049
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1031-L1049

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

theorem BN.perturbTied_ne_zero [Nonempty n] {z : n → Fin 2 → ℝ} {i0 : n}
    {v : Fin 2 → ℝ} (hnz : ∀ i, z i ≠ 0) (hv : euclid v = 1)
    {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < Finset.univ.inf' Finset.univ_nonempty fun i => euclid (z i))
    (i : n) : perturbTied z i0 v ε i ≠ 0 := by sorry
