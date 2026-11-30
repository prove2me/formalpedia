-- Prove2me | Theorems.hex_53.hex_ac.Thm_Ehrhart_JointHolomorphicLaurentFourierCompatibility_torusMonomial_angular_memLp
-- name    : Ehrhart.JointHolomorphicLaurentFourierCompatibility.torusMonomial_angular_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:48.222718+00:00
-- url     : https://prove2.me/theorems/53ac4aa4-483d-4c16-905c-67bd071b98c1
-- title:
--   Ehrhart.JointHolomorphicLaurentFourierCompatibility.torusMonomial_angular_memLp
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

theorem Ehrhart.JointHolomorphicLaurentFourierCompatibility.torusMonomial_angular_memLp {n : ℕ}
    (m : Fin n → ℤ) (x : Space n) :
    MemLp
      (fun θ : TorusCharacters.AngularTorus n =>
        WeightedTorusHilbert.torusMonomial m (x, θ))
      2 (WeightedTorusHilbert.angularMeasure n) := by sorry
