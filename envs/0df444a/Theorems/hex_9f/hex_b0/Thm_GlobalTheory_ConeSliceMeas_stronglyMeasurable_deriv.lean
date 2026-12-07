-- Prove2me | Theorems.hex_9f.hex_b0.Thm_GlobalTheory_ConeSliceMeas_stronglyMeasurable_deriv
-- name    : GlobalTheory.ConeSliceMeas.stronglyMeasurable_deriv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:46:26.960006+00:00
-- url     : https://prove2.me/theorems/9fb07be2-80cc-5196-a0a8-24fbab6ed085
-- title:
--   Cone Slice Meas: strongly Measurable deriv
-- statement:
--   The Cone Slice Meas construction uses the strongly Measurable deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseATwo.lean#L59-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerHaarLocalFactorCaseATwo.lean#L59-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
import Definitions.hex_fd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseA
import Definitions.hex_dd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseATwo
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory GlobalTheory.ConeSliceMeas
open GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ConeSliceMeas.stronglyMeasurable_deriv {D A L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] (_ : SecondCountableTopology A)
    (_ : TopologicalSpace.MetrizableSpace A) [TopologicalSpace L] [MeasurableSpace L] [BorelSpace L]
    (_ : SecondCountableTopology L) (f : A → L → SchwartzMap D ℂ)
    (hA : ∀ (T : SchwartzMap D ℂ →L[ℂ] ℂ) l, Continuous fun k => T (f k l))
    (hL : ∀ (T : SchwartzMap D ℂ →L[ℂ] ℂ) k, Continuous fun l => T (f k l)) (m : ℕ) (t : D) :
    StronglyMeasurable (Function.uncurry fun k l => iteratedFDeriv ℝ m (f k l) t) := by sorry
