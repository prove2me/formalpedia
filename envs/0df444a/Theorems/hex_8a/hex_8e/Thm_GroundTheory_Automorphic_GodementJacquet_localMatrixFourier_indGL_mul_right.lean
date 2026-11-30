-- Prove2me | Theorems.hex_8a.hex_8e.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_indGL_mul_right
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_indGL_mul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:27:59.538002+00:00
-- url     : https://prove2.me/theorems/8a8e3d34-7871-4da8-8116-1f05d6a7fb0a
-- title:
--   Godement Jacquet: local Matrix Fourier ind GL mul right
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier ind GL mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L158-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlockPoint.lean#L158-L168

import Mathlib
import Definitions.hex_2e.hex_c4.Def_GroundTheory_AutomorphicForms_GL2_GJFEHeightsilinear
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
variable [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
variable [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_indGL_mul_right {ψ : AddChar F Circle} {K : Subgroup (GL (Fin m) F)}
    (hK : K ≤ integralGL F m) {k : GL (Fin m) F} (hk : k ∈ K) (W : Matrix (Fin m) (Fin m) F) :
    localMatrixFourier ψ (indGL (K : Set (GL (Fin m) F))) (W * (k : Matrix (Fin m) (Fin m) F)) =
      localMatrixFourier ψ (indGL (K : Set (GL (Fin m) F))) W := by sorry
