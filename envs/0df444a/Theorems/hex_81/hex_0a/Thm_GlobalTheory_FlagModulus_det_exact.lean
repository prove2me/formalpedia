-- Prove2me | Theorems.hex_81.hex_0a.Thm_GlobalTheory_FlagModulus_det_exact
-- name    : GlobalTheory.FlagModulus.det_exact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:20:51.603585+00:00
-- url     : https://prove2.me/theorems/810af948-32de-5bc2-8e68-dd7ca94a0867
-- title:
--   Flag Modulus: det exact
-- statement:
--   The Flag Modulus construction uses the det exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L24-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L24-L43

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {K A B C : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

theorem GlobalTheory.FlagModulus.det_exact [FiniteDimensional K B] (i : A →ₗ[K] B) (π : B →ₗ[K] C)
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : LinearMap.range i = LinearMap.ker π)
    (a : A →ₗ[K] A) (b : B →ₗ[K] B) (c : C →ₗ[K] C)
    (ha : ∀ x, i (a x) = b (i x)) (hc : ∀ x, π (b x) = c (π x)) :
    LinearMap.det b = LinearMap.det a * LinearMap.det c := by sorry
