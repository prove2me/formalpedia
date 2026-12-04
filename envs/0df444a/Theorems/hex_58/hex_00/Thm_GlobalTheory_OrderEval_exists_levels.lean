-- Prove2me | Theorems.hex_58.hex_00.Thm_GlobalTheory_OrderEval_exists_levels
-- name    : GlobalTheory.OrderEval.exists_levels
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:29:11.98865+00:00
-- url     : https://prove2.me/theorems/58002c95-ec1b-5102-8bae-cc0bcf4d9eb7
-- title:
--   Order Eval: exists levels
-- statement:
--   The Order Eval construction uses the exists levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelOrderExponentsSmallValuationDetermina.lean#L249-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelOrderExponentsSmallValuationDetermina.lean#L249-L276

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSubDvdChoosePrimePowOfLtStatement
import Definitions.hex_74.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffAevalOneAddXPowSubOneNeZeroStatement
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotDvdCoeffAevalOneAddXPowSubOneStatement
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOneStatement
import Definitions.hex_94.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLowCoeffNotDvdOfCongrMulStatement
import Definitions.hex_25.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExponentStrictlyLeastWeightStatement
import Definitions.hex_f3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitFamilyOfFiniteCoefficientsStatement
import Definitions.hex_81.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelOrderExponentsSmallValuationDetermina
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.OrderEval

theorem GlobalTheory.OrderEval.exists_levels (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) (l : ℕ) (hl : l.Prime) (h0 : (l : O) ≠ 0) (hu : ¬ IsUnit (l : O))
    (J : Type) [Finite J] (v : J → ℕ) (W : ℕ) :
    ∃ N : ℕ, ∀ h : J → Polynomial O, (∀ y, ∃ w ≤ W, ¬ ϖ ^ (v y + 1) ∣ (h y).coeff w) →
      ∃ BB : Finset ℕ, BB.card ≤ N ∧ ∀ k, 1 ≤ k → k ∉ BB →
        ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
          [IsLocalHom (algebraMap O O')], Function.Injective (algebraMap O O') →
          ∀ ζ : O', IsPrimitiveRoot ζ (l ^ k) → ∀ y, Polynomial.aeval (ζ - 1) (h y) ≠ 0 ∧
            Formalism.MainNotions.BlochKatoReduction.Gen.nval O' l (Polynomial.aeval (ζ - 1) (h y)) ≤
              (v y : ℝ) / ((IsDiscreteValuationRing.addVal O (l : O)).toNat : ℝ)
                + W / (Nat.totient (l ^ k) : ℝ) := by sorry
