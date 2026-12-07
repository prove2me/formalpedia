-- Prove2me | Theorems.hex_c6.hex_2c.Thm_UpperTheory_G3_FixRing_fixed_ring_data
-- name    : UpperTheory.G3.FixRing.fixed_ring_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:37:02.739335+00:00
-- url     : https://prove2.me/theorems/c62ce116-dbb0-5deb-9fb2-043096e24e0e
-- title:
--   Fix Ring: fixed ring data
-- statement:
--   The Fix Ring construction uses the fixed ring data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/ExistsLocalQuadraticGaloisDataAtNonsplitPlace.lean#L194-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/ExistsLocalQuadraticGaloisDataAtNonsplitPlace.lean#L194-L260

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
open UpperTheory UpperTheory.G3 UpperTheory.G3.FixRing
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem UpperTheory.G3.FixRing.fixed_ring_data [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : IsUnramInv ϖ σ q) :
    ∃ (k : Type) (_ : CommRing k) (_ : IsLocalRing k) (_ : Algebra k (intL L))
      (c : intL L ≃ₐ[k] intL L) (p ω : intL L),
      UpperTheory.ConvolutionTheory.D.IsGal c 2 ∧ (∀ x : intL L, ((c x : intL L) : L) = σ x) ∧ c p = p ∧ p ≠ 0 ∧
      (∀ f : ℕ → intL L, (∀ m, ∃ e, f (m + 1) - f m = p ^ m * e) → ∃ l, ∀ m, ∃ e, f m - l = p ^ m * e) ∧
      (∀ x : intL L, (∀ m : ℕ, ∃ e, x = p ^ m * e) → x = 0) ∧
      Finite (intL L ⧸ Ideal.span {p}) ∧ IsUnit (ω - c ω) := by sorry
