-- Prove2me | Theorems.hex_64.hex_78.Thm_GroundTheory_Automorphic_GJGlobal_Modulus_measurePreserving_vecMul_unitriangular
-- name    : GroundTheory.Automorphic.GJGlobal.Modulus.measurePreserving_vecMul_unitriangular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:55.823199+00:00
-- url     : https://prove2.me/theorems/64786687-d79e-55fa-9ae0-18ac660e6512
-- title:
--   Modulus: measure Preserving vec Mul unitriangular
-- statement:
--   The Modulus construction uses the measure Preserving vec Mul unitriangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L22-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UnitriangularMeasure/AdeleCoordinateMeasure/GJGlobalModulus.lean#L22-L67

import Mathlib
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal GroundTheory.Automorphic.GJGlobal.Modulus
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R]
  [BorelSpace R] [SecondCountableTopology R] (μ : Measure R) [μ.IsAddLeftInvariant] [SigmaFinite μ]

theorem GroundTheory.Automorphic.GJGlobal.Modulus.measurePreserving_vecMul_unitriangular : ∀ {m : ℕ} (u : Matrix (Fin m) (Fin m) R),
    (∀ i j : Fin m, j < i → u i j = 0) → (∀ i, u i i = 1) →
    MeasurePreserving (fun x : Fin m → R => x ᵥ* u) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ)
  := by sorry
