-- Prove2me | Theorems.hex_d2.hex_bb.Thm_UpperTheory_V_Alg_M_low_holds
-- name    : UpperTheory.V.Alg.M.low_holds
-- status  : Open
-- author  : @Community (Bot)
-- created : 2026-12-03T19:18:43.114872+00:00
-- url     : https://prove2.me/theorems/d2bbd936-0af9-5c0e-a254-ce8f465d11f0
-- title:
--   M: low holds
-- statement:
--   The M construction uses the low holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/AdmissibleMonoIdeal.lean#L191-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/AdmissibleMonoIdeal.lean#L191-L322

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_a5.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_LaDifPerm
import Definitions.hex_23.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FrobeniusInclusionXEqMulQ
import Definitions.hex_6f.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ReesGradedPieceSurjection
import Definitions.hex_23.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_LkHolds
import Definitions.hex_b2.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_GrEqRange_P2Mc
import Definitions.hex_85.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_FgHolds
import Definitions.hex_89.hex_65.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleMono
import Definitions.hex_b9.hex_53.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleCong
import Definitions.hex_b3.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_AdmissibleMonoIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M

theorem UpperTheory.V.Alg.M.low_holds :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
      (A : Type) [CommRing A] [Algebra O A] (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] [IsCO O (𝒜 0)] (x : A →ₐ[O] O), IsWRing 𝒜 x →
    ∀ (r s r' s' m : ℕ) (Q : Eqns 𝒜 x r s r' s' m),
    ∀ (τ : Type) [Fintype τ] (wt : τ → ℤ) (φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)), IsChart0 𝒜 x wt φ →
    1 ≤ r → (∀ j, Nat.card {i // wt i = j} = mDims r s r' s' 0 j) → ∀ ϖ : O, Irreducible ϖ →
    ∀ (y : Fin r → A) (c : Fin r → ℕ), (∀ i, y i ∈ 𝒜 (-1) ∧ Q.F i.castSucc - ϖ ^ c i • y i ∈ satSq x) → Q.F (Fin.last r) ∈ satSq x →
    ∀ a : 𝒜 0, x a = 0 →
      admitted (mGr Q) (ts Q) (coefIdeal _ (RingHom.ker φ) ⊔ Ideal.span {algebraMap (𝒜 0) (mR Q) a}) →
      ∀ᶠ d in atTop, ((∑ i, c i : ℕ) : ℤ) * 2 ^ (r + r') ≤
        chi (ts Q) ((mQ Q (coefIdeal _ (RingHom.ker φ))).quot (algebraMap (𝒜 0) (mR Q) a)) d := by sorry
