-- Prove2me | Theorems.hex_d7.hex_10.Thm_Ehrhart_JointHolomorphicLaurentFourierCompatibility_logarithmicPoint_update_insertNth
-- name    : Ehrhart.JointHolomorphicLaurentFourierCompatibility.logarithmicPoint_update_insertNth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:48.222718+00:00
-- url     : https://prove2.me/theorems/d710683b-90eb-48a6-a693-d4b2207d8c7a
-- title:
--   Ehrhart.JointHolomorphicLaurentFourierCompatibility.logarithmicPoint_update_insertNth
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.JointHolomorphicLaurentFourierCompatibility
open Set MeasureTheory Filter Complex
open scoped BigOperators ComplexConjugate ENNReal Topology InnerProductSpace
attribute [local instance] Ehrhart.JointHolomorphicLaurentFourierCompatibility._p2m_local_instance_3610026555_13915
attribute [local instance] Ehrhart.JointHolomorphicLaurentFourierCompatibility._p2m_local_instance_3610026555_13918

theorem Ehrhart.JointHolomorphicLaurentFourierCompatibility.logarithmicPoint_update_insertNth {n : ℕ}
    (x : Space (n + 1))
    (i : Fin (n + 1)) (a : ℝ)
    (y : Fin n → ℝ) (t : ℝ) :
    logarithmicPoint (Function.update x i a) (i.insertNth t y) =
      fun j => if j = i
        then (a : ℂ) / 2 +
          (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)
        else logarithmicPoint x (i.insertNth 0 y) j := by sorry
