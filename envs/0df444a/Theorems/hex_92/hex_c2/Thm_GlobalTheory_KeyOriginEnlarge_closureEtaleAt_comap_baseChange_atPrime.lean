-- Prove2me | Theorems.hex_92.hex_c2.Thm_GlobalTheory_KeyOriginEnlarge_closureEtaleAt_comap_baseChange_atPrime
-- name    : GlobalTheory.KeyOriginEnlarge.closureEtaleAt_comap_baseChange_atPrime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:14:06.17348+00:00
-- url     : https://prove2.me/theorems/92c207cc-8bba-5f37-a4a0-c760ec513ee9
-- title:
--   Key Origin Enlarge: closure Etale At comap base Change at Prime
-- statement:
--   The Key Origin Enlarge construction uses the closure Etale At comap base Change at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeBaseChangeOfIntegralClosureEtale.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAtPrimeBaseChangeOfIntegralClosureEtale.lean#L11-L39

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_fd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAtPrimeBaseChangeOfIntegralClosureEtale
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
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginEnlarge

theorem GlobalTheory.KeyOriginEnlarge.closureEtaleAt_comap_baseChange_atPrime : ∀ (A R R₁ DA : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing R₁]
    [CommRing DA] [Algebra (GenFib A R) DA] (κ : R →+* R₁) (P₁ : Ideal R₁) [P₁.IsPrime],
    GlobalTheory.KeyOriginEnlarge.ClosureEtaleAt A R DA (P₁.comap κ) →
    letI := closureAlg A R DA
    letI : Algebra R (Localization.AtPrime P₁) :=
      ((algebraMap R₁ (Localization.AtPrime P₁)).comp κ).toAlgebra
    Algebra.Etale (Localization.AtPrime P₁) (Localization.AtPrime P₁ ⊗[R] closure A R DA) := by sorry
