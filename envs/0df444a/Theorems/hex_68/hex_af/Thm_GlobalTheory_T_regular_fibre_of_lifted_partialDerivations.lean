-- Prove2me | Theorems.hex_68.hex_af.Thm_GlobalTheory_T_regular_fibre_of_lifted_partialDerivations
-- name    : GlobalTheory.T.regular_fibre_of_lifted_partialDerivations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:22:11.370048+00:00
-- url     : https://prove2.me/theorems/68afa750-4e05-5977-b3c5-e6c6cba947d3
-- title:
--   T: regular fibre of lifted partial Derivations
-- statement:
--   The T construction uses the regular fibre of lifted partial Derivations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFibreOfLiftedPartialDerivationsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularFibreOfLiftedPartialDerivationsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFibreOfLiftedPartialDerivations
import Mathlib
import Definitions.hex_30.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFibreOfLiftedPartialDerivationsStatement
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

theorem GlobalTheory.T.regular_fibre_of_lifted_partialDerivations : ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)] (σ : Type) [Finite σ] (B K : Type) [CommRing B] [IsRegularRing B] [Algebra (MvPolynomial σ Λ) B] [Field K] [Algebra (MvPolynomial σ Λ) K] [Algebra.EssFiniteType (MvPolynomial σ Λ) K], (∀ a : Λ, algebraMap (MvPolynomial σ Λ) K (MvPolynomial.C a) = 0 → a = 0) → (∀ s : σ, ∃ D : Derivation ℤ B B, ∀ x, D (algebraMap (MvPolynomial σ Λ) B x) = algebraMap (MvPolynomial σ Λ) B (MvPolynomial.pderiv s x)) → IsRegularRing (B ⊗[MvPolynomial σ Λ] K) := by sorry
