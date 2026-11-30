-- Prove2me | Theorems.hex_5b.hex_44.Thm_GlobalTheory_TraceClasses_finite_not_form
-- name    : GlobalTheory.TraceClasses.finite_not_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:03.369055+00:00
-- url     : https://prove2.me/theorems/5b44e096-1f8d-582f-909e-c5e8a1a47dc6
-- title:
--   Trace Classes: finite not form
-- statement:
--   The Trace Classes construction uses the finite not form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L187-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L187-L225

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable {F K}

theorem GlobalTheory.TraceClasses.finite_not_form {d : K} (hd : d ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | ∃ u : (v.adicCompletion F ⊗[F] K)ˣ,
      ((algebraMap (v.adicCompletion F) (v.adicCompletion F ⊗[F] K)).comp
        (v.adicCompletionIntegers F).subtype).IsIntegralElem u ∧
      ((algebraMap (v.adicCompletion F) (v.adicCompletion F ⊗[F] K)).comp
        (v.adicCompletionIntegers F).subtype).IsIntegralElem (u⁻¹ : (v.adicCompletion F ⊗[F] K)ˣ) ∧
      ¬ IsValue (1 ⊗ₜ d) (u : v.adicCompletion F ⊗[F] K)}.Finite := by sorry
