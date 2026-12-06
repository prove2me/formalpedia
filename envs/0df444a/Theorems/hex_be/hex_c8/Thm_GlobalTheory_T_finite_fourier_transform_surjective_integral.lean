-- Prove2me | Theorems.hex_be.hex_c8.Thm_GlobalTheory_T_finite_fourier_transform_surjective_integral
-- name    : GlobalTheory.T.finite_fourier_transform_surjective_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:28:24.665967+00:00
-- url     : https://prove2.me/theorems/bec8baae-b8bc-58aa-9842-54892036d397
-- title:
--   T: finite fourier transform surjective integral
-- statement:
--   The T construction uses the finite fourier transform surjective integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFourierTransformSurjectiveIntegralStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFourierTransformSurjectiveIntegralStatement.lean#L10-L13

import Mathlib
import Definitions.hex_1a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegral
import Mathlib
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_5d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegralStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_fourier_transform_surjective_integral : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ],
    ∃ ei : SInf F κ →L[ℂ] SInf F κ, Function.Surjective ei ∧ (∀ f y, ei f y = ∫ x, f x * eInf x y ∂(measI F κ)) ∧
      ∀ (f : SInf F κ) y, Continuous (fun x => f x * eInf x y) ∧ Integrable (fun x => f x * eInf x y) (measI F κ) := by sorry
