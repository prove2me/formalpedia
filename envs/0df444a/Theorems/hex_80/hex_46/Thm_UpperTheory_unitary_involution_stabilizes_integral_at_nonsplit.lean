-- Prove2me | Theorems.hex_80.hex_46.Thm_UpperTheory_unitary_involution_stabilizes_integral_at_nonsplit
-- name    : UpperTheory.unitary_involution_stabilizes_integral_at_nonsplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:38:21.205489+00:00
-- url     : https://prove2.me/theorems/80469a1d-b6e7-579e-a6d8-f55a1eed4f07
-- title:
--   Upper Theory: unitary involution stabilizes integral at nonsplit
-- statement:
--   The Upper Theory construction uses the unitary involution stabilizes integral at nonsplit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/UnitaryInvolutionStabilizesIntegralAtNonsplit.lean#L20-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/UnitaryInvolutionStabilizesIntegralAtNonsplit.lean#L20-L103

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_f6.hex_26.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_ExistsLocalQuadraticGaloisDataAtNonsplitPlace
import Definitions.hex_dd.hex_00.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_TwistedConjOfCharpolyMulGalConjEqOfSeparable
import Definitions.hex_88.hex_cf.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_NormInOfFreeAlgebraOfCompleteQuadratic
import Definitions.hex_1d.hex_a4.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_UnitaryInvolutionStabilizesIntegralAtNonsplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem UpperTheory.unitary_involution_stabilizes_integral_at_nonsplit :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (u δ : GL (Fin n) E),
        (∀ g, thE E n g = u * UpperTheory.ConvolutionTheory.D.th (IsCMField.complexConj E) g * u⁻¹) →
        u * UpperTheory.ConvolutionTheory.D.th (IsCMField.complexConj E) u = 1 → ∀ w : Pl E, ¬ IsSplitAt w →
        (∀ g : GLw n w, (thL n w g).val = u.val.map (algebraMap E _) * ((g⁻¹ : GLw n w).val.map (cj w))ᵀ * (u⁻¹ : GL (Fin n) E).val.map (algebraMap E _)) →
        GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) u ∈ GlobalTheory.LFun.KGL w n →
        GeneralLinearGroup.map (algebraMap E (w.adicCompletion E)) δ ∈ GlobalTheory.LFun.KGL w n →
        (∀ Q : (Ov E w)[X], Q.map (Ov E w).subtype = atPl w (UpperTheory.ConvolutionTheory.G3.gpol δ) → Q.Separable) →
        ∀ y ∈ GlobalTheory.LFun.KGL w n, UpperTheory.ConvolutionTheory.G3.lpol w y = atPl w (UpperTheory.ConvolutionTheory.G3.gpol δ) →
          ∃ k ∈ GlobalTheory.LFun.KGL w n, y = k⁻¹ * locEl n w δ * thL n w k := by sorry
