-- Prove2me | Theorems.hex_71.hex_25.Thm_UpperTheory_V_Alg_M_admissibility_holds
-- name    : UpperTheory.V.Alg.M.admissibility_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:18:34.266326+00:00
-- url     : https://prove2.me/theorems/7125da10-7934-5a88-9d3b-81e8e3c83500
-- title:
--   M: admissibility holds
-- statement:
--   The M construction uses the admissibility holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/AdmissibilityHolds.lean#L30-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/AdmissibilityHolds.lean#L30-L77

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_fb.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ExistsSecNotMem
import Definitions.hex_74.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_SameDegreeZeroOfRestriction
import Definitions.hex_36.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_PrimeMaximalOrKernel
import Definitions.hex_c6.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_TspHolds
import Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_GrEqRange
import Definitions.hex_85.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FgHolds
import Definitions.hex_1a.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_HomHolds
import Definitions.hex_7f.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_AdmissibilityHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M

theorem UpperTheory.V.Alg.M.admissibility_holds :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (K : Type) [Field K] [Algebra O K] [IsAlgClosed K] [FaithfulSMul O K]
      (A : Type) [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] [IsCO O (𝒜 0)] (x : A →ₐ[O] O), IsWRing 𝒜 x →
    ∀ (r s r' s' m : ℕ) (Q : Eqns 𝒜 x r s r' s' m),
    SpansCot x 𝒜 (-1) Q.F → SpansCot x 𝒜 (-2) Q.G → M2 𝒜 Q.ideal → M3 𝒜 K x Q.ideal →
    ∀ a : 𝒜 0, M5 𝒜 K x Q.ideal a → ∀ J : Ideal (mR Q), (∀ i, algebraMap (𝒜 0) (mR Q) ⟨Q.Z i, (Q.hZ i).1⟩ ∈ J) →
      admitted (mGr Q) (ts Q ++ [(0, algebraMap (𝒜 0) (mR Q) a)]) J := by sorry
