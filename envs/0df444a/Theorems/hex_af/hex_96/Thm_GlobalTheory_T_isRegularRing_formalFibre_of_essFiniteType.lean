-- Prove2me | Theorems.hex_af.hex_96.Thm_GlobalTheory_T_isRegularRing_formalFibre_of_essFiniteType
-- name    : GlobalTheory.T.isRegularRing_formalFibre_of_essFiniteType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:20:18.831004+00:00
-- url     : https://prove2.me/theorems/af969211-74ae-586f-8ec5-c5ec6196a108
-- title:
--   T: is Regular Ring formal Fibre of ess Finite Type
-- statement:
--   The T construction uses the is Regular Ring formal Fibre of ess Finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingOfEssFiniteTypeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsRegularRingOfEssFiniteTypeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingOfEssFiniteType
import Mathlib
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingOfEssFiniteTypeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isRegularRing_formalFibre_of_essFiniteType : ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)] (R K : Type) [CommRing R] [IsLocalRing R] [Algebra Λ R] [Algebra.EssFiniteType Λ R] [Field K] [Algebra R K] [Algebra.EssFiniteType R K], (∀ a : Λ, algebraMap R K (algebraMap Λ R a) = 0 → a = 0) → IsRegularRing (AdicCompletion (maximalIdeal R) R ⊗[R] K) := by sorry
