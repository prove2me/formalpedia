-- Prove2me | Theorems.hex_4b.hex_e7.Thm_UpperTheory_V_Alg_M_exists_mem_oz_pow_coeff_ne_zero_unique
-- name    : UpperTheory.V.Alg.M.exists_mem_oz_pow_coeff_ne_zero_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:26.819868+00:00
-- url     : https://prove2.me/theorems/4be7b6f4-c373-457d-831b-235841987840
-- title:
--   M: exists mem oz pow coeff ne zero unique
-- statement:
--   The M construction uses the exists mem oz pow coeff ne zero unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ChartLeadingWeightTwo.lean#L381-L391
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/ChartLeadingWeightTwo.lean#L381-L391

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_6a.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_NegWeightLe
import Definitions.hex_6d.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ChartLeadingWeightTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M

theorem UpperTheory.V.Alg.M.exists_mem_oz_pow_coeff_ne_zero_unique :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (A : Type) [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] [IsCO O (𝒜 0)] (x : A →ₐ[O] O), IsWRing 𝒜 x →
    ∀ (τ : Type) [Fintype τ] (wt : τ → ℤ) (φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)), IsChart0 𝒜 x wt φ →
    ∀ (a b : ℕ) (ν : τ →₀ ℕ), Finsupp.weight (negW wt) ν = 2 * a → Finsupp.weight (posW wt) ν = 2 * b →
      ∃ f ∈ oz 𝒜 (-2) ^ a * oz 𝒜 2 ^ b, MvPowerSeries.coeff ν (φ f) ≠ 0 ∧
        ∀ ν', Finsupp.weight (negW wt) ν' = 2 * a → ν' ≠ ν → MvPowerSeries.coeff ν' (φ f) = 0 := by sorry
