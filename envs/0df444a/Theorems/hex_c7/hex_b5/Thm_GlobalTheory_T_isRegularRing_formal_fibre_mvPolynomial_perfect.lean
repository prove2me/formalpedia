-- Prove2me | Theorems.hex_c7.hex_b5.Thm_GlobalTheory_T_isRegularRing_formal_fibre_mvPolynomial_perfect
-- name    : GlobalTheory.T.isRegularRing_formal_fibre_mvPolynomial_perfect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:22:22.249475+00:00
-- url     : https://prove2.me/theorems/c7b52dcd-a287-5ff3-aedc-6d855263aeb6
-- title:
--   T: is Regular Ring formal fibre mv Polynomial perfect
-- statement:
--   The T construction uses the is Regular Ring formal fibre mv Polynomial perfect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularRingFormalFibreMvPolynomialPerfectStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularRingFormalFibreMvPolynomialPerfectStatement.lean#L6-L7

import Mathlib
import Definitions.hex_44.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularRingFormalFibreMvPolynomialPerfect
import Mathlib
import Definitions.hex_6c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularRingFormalFibreMvPolynomialPerfectStatement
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

theorem GlobalTheory.T.isRegularRing_formal_fibre_mvPolynomial_perfect : ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)] (n : ℕ) (P : Ideal (MvPolynomial (Fin n) Λ)) [P.IsPrime] (K : Type) [Field K] [Algebra (Localization.AtPrime P) K] [Algebra.EssFiniteType (Localization.AtPrime P) K], (∀ a : Λ, algebraMap (Localization.AtPrime P) K (algebraMap Λ (Localization.AtPrime P) a) = 0 → a = 0) → IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P) ⊗[Localization.AtPrime P] K) := by sorry
