-- Prove2me | Theorems.hex_4d.hex_33.Thm_UpperTheory_V_Alg_M_latfil_holds
-- name    : UpperTheory.V.Alg.M.latfil_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:06:12.378542+00:00
-- url     : https://prove2.me/theorems/4d33725e-f936-5aaf-ae62-4d873420d50a
-- title:
--   M: latfil holds
-- statement:
--   The M construction uses the latfil holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/Latfil.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/Latfil.lean#L56-L78

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_6a.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_NegWeightLe
import Definitions.hex_15.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_Satfil
import Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_Latfil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M

theorem UpperTheory.V.Alg.M.latfil_holds :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (A : Type) [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] [IsCO O (𝒜 0)] (x : A →ₐ[O] O), IsWRing 𝒜 x →
    ∀ (τ : Type) [Fintype τ] (wt : τ → ℤ) (φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)), IsChart0 𝒜 x wt φ →
    ∀ F ∈ 𝒜 (-1), F ∈ satSq x → ∀ (μ : Fin 3 →₀ ℕ) (f : A), f ∈ lat (mN 𝒜 F) μ →
      f ∈ 𝒜 (2 * ((μ 1 : ℤ) - μ 0 - μ 2)) ∧ φ f ∈ fil (FractionRing O) wt (2 * μ 0 + 4 * μ 2) := by sorry
