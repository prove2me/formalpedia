-- Prove2me | Theorems.hex_8b.hex_08.Thm_GlobalTheory_AdmInt_exists_iterated_integral_comm
-- name    : GlobalTheory.AdmInt.exists_iterated_integral_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:29:15.404105+00:00
-- url     : https://prove2.me/theorems/8b08567a-87f2-5662-a80a-f372a300a4c8
-- title:
--   Adm Int: exists iterated integral comm
-- statement:
--   The Adm Int construction uses the exists iterated integral comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleIntegralInterchange.lean#L24-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleIntegralInterchange.lean#L24-L76

import Mathlib
import Definitions.hex_72.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousOfSeminormBoundsStatement
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBoundsStatement
import Definitions.hex_8d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBoundsStatement
import Definitions.hex_a4.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuousStatement
import Definitions.hex_6d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalSeminormBoundStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleIntegralInterchange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.AdmInt
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

theorem GlobalTheory.AdmInt.exists_iterated_integral_comm {S₁ S₂ : Type} [TopologicalSpace S₁] [SecondCountableTopology S₁]
    [MeasurableSpace S₁] [BorelSpace S₁] [TopologicalSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂]
    [BorelSpace S₂] (μ₁ : Measure S₁) (μ₂ : Measure S₂) [IsFiniteMeasure μ₁] (f : S₁ → S₂ → SchwartzMap D ℂ)
    (hw : ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, Continuous fun p : S₁ × S₂ => T (f p.1 p.2))
    (hb : ∀ m n : ℕ, ∃ c : S₂ → ℝ, Continuous c ∧ Integrable c μ₂ ∧ ∀ s t, SchwartzMap.seminorm ℂ m n (f s t) ≤ c t) :
    ∃ F : SchwartzMap D ℂ, ∀ T : SchwartzMap D ℂ →L[ℂ] ℂ, (∀ s, Integrable (fun t => T (f s t)) μ₂) ∧
      Integrable (fun s => ∫ t, T (f s t) ∂μ₂) μ₁ ∧ T F = ∫ s, ∫ t, T (f s t) ∂μ₂ ∂μ₁ := by sorry
