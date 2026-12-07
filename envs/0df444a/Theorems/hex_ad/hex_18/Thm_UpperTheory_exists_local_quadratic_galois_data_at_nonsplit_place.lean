-- Prove2me | Theorems.hex_ad.hex_18.Thm_UpperTheory_exists_local_quadratic_galois_data_at_nonsplit_place
-- name    : UpperTheory.exists_local_quadratic_galois_data_at_nonsplit_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:49.038988+00:00
-- url     : https://prove2.me/theorems/ad187cd6-8d73-575d-9019-0d0301890456
-- title:
--   Upper Theory: exists local quadratic galois data at nonsplit place
-- statement:
--   The Upper Theory construction uses the exists local quadratic galois data at nonsplit place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/ExistsLocalQuadraticGaloisDataAtNonsplitPlace.lean#L266-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/ExistsLocalQuadraticGaloisDataAtNonsplitPlace.lean#L266-L275

import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_87.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_IsHerm
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_f6.hex_26.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_ExistsLocalQuadraticGaloisDataAtNonsplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct

theorem UpperTheory.exists_local_quadratic_galois_data_at_nonsplit_place :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ w : Pl E, ¬ IsSplitAt w →
        ∃ (k : Type) (_ : CommRing k) (_ : IsLocalRing k) (_ : Algebra k (Ov E w)) (c : Ov E w ≃ₐ[k] Ov E w) (ϖ ω : Ov E w),
          UpperTheory.ConvolutionTheory.D.IsGal c 2 ∧ (∀ x : Ov E w, ((c x : Ov E w) : w.adicCompletion E) = cj w x) ∧ c ϖ = ϖ ∧ ϖ ≠ 0 ∧
          (∀ f : ℕ → Ov E w, (∀ m, ∃ e, f (m + 1) - f m = ϖ ^ m * e) → ∃ L, ∀ m, ∃ e, f m - L = ϖ ^ m * e) ∧
          (∀ x : Ov E w, (∀ m : ℕ, ∃ e, x = ϖ ^ m * e) → x = 0) ∧
          Finite (Ov E w ⧸ Ideal.span {ϖ}) ∧ IsUnit (ω - c ω) := by sorry
