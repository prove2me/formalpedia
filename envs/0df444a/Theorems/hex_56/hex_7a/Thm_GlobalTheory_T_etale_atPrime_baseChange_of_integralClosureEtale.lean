-- Prove2me | Theorems.hex_56.hex_7a.Thm_GlobalTheory_T_etale_atPrime_baseChange_of_integralClosureEtale
-- name    : GlobalTheory.T.etale_atPrime_baseChange_of_integralClosureEtale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:24.870204+00:00
-- url     : https://prove2.me/theorems/567a0659-d193-5cef-a135-ba0303faef19
-- title:
--   T: etale at Prime base Change of integral Closure Etale
-- statement:
--   The T construction uses the etale at Prime base Change of integral Closure Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeBaseChangeOfIntegralClosureEtaleStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeBaseChangeOfIntegralClosureEtaleStatement.lean#L9-L16

import Mathlib
import Definitions.hex_fd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeBaseChangeOfIntegralClosureEtale
import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_ea.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeBaseChangeOfIntegralClosureEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth GlobalTheory.KeyOriginBC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_atPrime_baseChange_of_integralClosureEtale : ∀ (A R R₁ DA : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing R₁]
    [CommRing DA] [Algebra (GenFib A R) DA] (κ : R →+* R₁) (P₁ : Ideal R₁) [P₁.IsPrime],
    GlobalTheory.KeyOriginEnlarge.ClosureEtaleAt A R DA (P₁.comap κ) →
    letI := closureAlg A R DA
    letI : Algebra R (Localization.AtPrime P₁) :=
      ((algebraMap R₁ (Localization.AtPrime P₁)).comp κ).toAlgebra
    Algebra.Etale (Localization.AtPrime P₁) (Localization.AtPrime P₁ ⊗[R] closure A R DA) := by sorry
