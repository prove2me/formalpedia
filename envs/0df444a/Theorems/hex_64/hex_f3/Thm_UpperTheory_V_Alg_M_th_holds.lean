-- Prove2me | Theorems.hex_64.hex_f3.Thm_UpperTheory_V_Alg_M_th_holds
-- name    : UpperTheory.V.Alg.M.th_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:33.512231+00:00
-- url     : https://prove2.me/theorems/64f30132-f94e-5f07-9e84-a5f92289ff99
-- title:
--   M: th holds
-- statement:
--   The M construction uses the th holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/HerbrandFinLen.lean#L189-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/HerbrandFinLen.lean#L189-L259

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_b8.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_LengthQuotientSpanEqFinsumValuation
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_SnakeLen
import Definitions.hex_a5.hex_0b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthExact
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_7d.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_HerbrandFinLen
import Theorems.hex_6f.hex_29.Thm_P2M_UpperTheory_V_abelian__snake_len_78375eef1956

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
open UpperTheory.V.abelian₂ (invLen coinvLen snake_len)
open scoped Pointwise

theorem UpperTheory.V.Alg.M.th_holds :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (K : Type) [Field K] [Algebra O K] [IsAlgClosed K] [FaithfulSMul O K] (v : K → ℝ), IsNVal O K v →
    ∀ (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (M : Type) [AddCommGroup M] [Module B M] [Module.Finite B M],
      Module.Finite O (B ⧸ Module.annihilator B M) → ∀ (a : B) (S : Finset (B →ₐ[O] K)) (c : ℕ),
      (∀ σ ∈ S, σ a ≠ 0 ∧ 0 ≤ v (σ a) ∧ locLen σ M ≤ c) → (∀ σ : B →ₐ[O] K, σ ∉ S → locLen σ M = 0) →
      (theta a M : ℝ) ≤ c * ∑ σ ∈ S, v (σ a) := by sorry
