-- Prove2me | Theorems.hex_71.hex_f5.Thm_GlobalTheory_regularFibre_of_liftedPartialDerivations
-- name    : GlobalTheory.regularFibre_of_liftedPartialDerivations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:50:06.077819+00:00
-- url     : https://prove2.me/theorems/71f57623-a032-510e-99a3-cd65859727c7
-- title:
--   Global Theory: regular Fibre of lifted Partial Derivations
-- statement:
--   The Global Theory construction uses the regular Fibre of lifted Partial Derivations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFibreOfLiftedPartialDerivations.lean#L10-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFibreOfLiftedPartialDerivations.lean#L10-L74

import Mathlib
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationExtendMvPolynomialStatement
import Definitions.hex_12.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFibreOfJacobianDerivationsStatement
import Definitions.hex_b7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericJacobianDataIteratedStatement
import Definitions.hex_21.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialTensorBaseChangeRingEquivStatement
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFibreOfLiftedPartialDerivations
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

theorem GlobalTheory.regularFibre_of_liftedPartialDerivations :
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)] (σ : Type) [Finite σ] (B K : Type) [CommRing B] [IsRegularRing B] [Algebra (MvPolynomial σ Λ) B] [Field K] [Algebra (MvPolynomial σ Λ) K] [Algebra.EssFiniteType (MvPolynomial σ Λ) K], (∀ a : Λ, algebraMap (MvPolynomial σ Λ) K (MvPolynomial.C a) = 0 → a = 0) → (∀ s : σ, ∃ D : Derivation ℤ B B, ∀ x, D (algebraMap (MvPolynomial σ Λ) B x) = algebraMap (MvPolynomial σ Λ) B (MvPolynomial.pderiv s x)) → IsRegularRing (B ⊗[MvPolynomial σ Λ] K) := by sorry
