-- Prove2me | Theorems.hex_d0.hex_4f.Thm_GlobalTheory_isRegularRing_adicCompletion_tensor_of_mvPolynomial
-- name    : GlobalTheory.isRegularRing_adicCompletion_tensor_of_mvPolynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:37:10.085337+00:00
-- url     : https://prove2.me/theorems/d04f6538-9199-5b23-af32-d85c53146866
-- title:
--   Global Theory: is Regular Ring adic Completion tensor of mv Polynomial
-- statement:
--   The Global Theory construction uses the is Regular Ring adic Completion tensor of mv Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularRingFormalFibreMvPolynomialPerfect.lean#L10-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularRingFormalFibreMvPolynomialPerfect.lean#L10-L45

import Mathlib
import Definitions.hex_56.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRegularLocalRingAdicCompletion
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendAdicCompletionLocalizationStatement
import Definitions.hex_30.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFibreOfLiftedPartialDerivationsStatement
import Definitions.hex_44.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularRingFormalFibreMvPolynomialPerfect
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
open GlobalTheory

theorem GlobalTheory.isRegularRing_adicCompletion_tensor_of_mvPolynomial :
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)] (n : ℕ)
      (P : Ideal (MvPolynomial (Fin n) Λ)) [P.IsPrime] (K : Type) [Field K]
      [Algebra (Localization.AtPrime P) K] [Algebra.EssFiniteType (Localization.AtPrime P) K],
      (∀ a : Λ, algebraMap (Localization.AtPrime P) K
        (algebraMap Λ (Localization.AtPrime P) a) = 0 → a = 0) →
      IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime P))
        (Localization.AtPrime P) ⊗[Localization.AtPrime P] K) := by sorry
