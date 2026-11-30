-- Prove2me | Theorems.hex_7b.hex_04.Thm_UpperTheory_V_Alg_M_length_quotient_span_eq_finsum_valuation
-- name    : UpperTheory.V.Alg.M.length_quotient_span_eq_finsum_valuation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:43.758199+00:00
-- url     : https://prove2.me/theorems/7b04e21a-1bfa-56e5-ad6b-dde43e37815f
-- title:
--   M: length quotient span eq finsum valuation
-- statement:
--   The M construction uses the length quotient span eq finsum valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/LengthQuotientSpanEqFinsumValuation.lean#L115-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/LengthQuotientSpanEqFinsumValuation.lean#L115-L140

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_10.hex_c3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthDet
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.DedekindDomain.Instances
import Definitions.hex_b8.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_LengthQuotientSpanEqFinsumValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
open scoped nonZeroDivisors

theorem UpperTheory.V.Alg.M.length_quotient_span_eq_finsum_valuation :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (K : Type) [Field K] [Algebra O K] [IsAlgClosed K] [FaithfulSMul O K] (v : K → ℝ), IsNVal O K v →
    ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra O D] [Module.Finite O D] [FaithfulSMul O D] (a : D), a ≠ 0 →
      Finite (D →ₐ[O] K) ∧ Module.length O (D ⧸ Ideal.span {a}) ≠ ⊤ ∧
      (((Module.length O (D ⧸ Ideal.span {a})).toNat : ℕ) : ℝ) = ∑ᶠ σ : D →ₐ[O] K, v (σ a) := by sorry
