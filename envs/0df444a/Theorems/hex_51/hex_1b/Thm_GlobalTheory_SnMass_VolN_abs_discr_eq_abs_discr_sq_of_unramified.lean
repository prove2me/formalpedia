-- Prove2me | Theorems.hex_51.hex_1b.Thm_GlobalTheory_SnMass_VolN_abs_discr_eq_abs_discr_sq_of_unramified
-- name    : GlobalTheory.SnMass.VolN.abs_discr_eq_abs_discr_sq_of_unramified
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:02:26.720659+00:00
-- url     : https://prove2.me/theorems/511b6ffe-5017-593b-a04b-9197687809ce
-- title:
--   Vol N: abs discr eq abs discr sq of unramified
-- statement:
--   The Vol N construction uses the abs discr eq abs discr sq of unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsDiscrEqSqOfUnramifiedCmExtension.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsDiscrEqSqOfUnramifiedCmExtension.lean#L9-L17

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_41.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsDiscrEqSqOfUnramifiedCmExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN

theorem GlobalTheory.SnMass.VolN.abs_discr_eq_abs_discr_sq_of_unramified : ∀ (F E : Type) [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    Algebra.FormallyUnramified (𝓞 F) (𝓞 E) → |(discr E : ℝ)| = |(discr F : ℝ)| ^ 2 := by sorry
