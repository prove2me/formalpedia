-- Prove2me | Theorems.hex_83.hex_52.Thm_GroundTheory_Automorphic_GodementJacquet_localMatrixFourier_mul_right_of_invariant
-- name    : GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_mul_right_of_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:05.992255+00:00
-- url     : https://prove2.me/theorems/8352f460-8de5-5c42-8bc4-efe0412a9e4c
-- title:
--   Godement Jacquet: local Matrix Fourier mul right of invariant
-- statement:
--   The Godement Jacquet construction uses the local Matrix Fourier mul right of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L262-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L262-L290

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {m : ℕ} [MeasurableSpace (GL (Fin m) F)]
  [BorelSpace (GL (Fin m) F)]

theorem GroundTheory.Automorphic.GodementJacquet.localMatrixFourier_mul_right_of_invariant {ψ : AddChar F Circle}
    {Φ : Matrix (Fin m) (Fin m) F → ℂ} {k : GL (Fin m) F} (hk : k ∈ integralGL F m)
    (hΦ : ∀ x, Φ (((k⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) * x) = Φ x)
    (y : Matrix (Fin m) (Fin m) F) :
    GJMatrix.localMatrixFourier ψ Φ (y * (k : Matrix (Fin m) (Fin m) F)) =
      GJMatrix.localMatrixFourier ψ Φ y := by sorry
