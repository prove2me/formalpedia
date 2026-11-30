-- Prove2me | Theorems.hex_4a.hex_0f.Thm_GlobalTheory_OrderEval_exists_low_coeff_of_limit
-- name    : GlobalTheory.OrderEval.exists_low_coeff_of_limit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:43:32.538312+00:00
-- url     : https://prove2.me/theorems/4a0ff915-5c33-590d-8ae9-78158c7ff071
-- title:
--   Order Eval: exists low coeff of limit
-- statement:
--   The Order Eval construction uses the exists low coeff of limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelOrderExponentsSmallValuationDetermina.lean#L43-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelOrderExponentsSmallValuationDetermina.lean#L43-L138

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

theorem GlobalTheory.OrderEval.exists_low_coeff_of_limit (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) (l : ℕ) (hl : l.Prime) (hd : ϖ ∣ (l : O))
    (σ : Type) [Fintype σ] (ρ : ℕ) (τ : Fin ρ ≃ σ) (D M₀ : ℕ) (I : Type) [Finite I] (μ : I → ℕ)
    (F : ℕ → I → MvPolynomial σ O)
    (hF : ∀ M, M₀ ≤ M → ∀ x, ∃ m : σ →₀ ℕ, m.degree ≤ D ∧ ¬ ϖ ^ (μ x + 1) ∣ (F M x).coeff m) :
    ∃ a : ℕ, ∀ e : σ → ℕ, (∀ i' i : Fin ρ, i' < i → e (τ i') + a ≤ e (τ i)) →
      ∃ W : ℕ, ∀ M₁, ∃ M, M₁ ≤ M ∧ ∀ x, ∃ w ≤ W, ¬ ϖ ^ (μ x + 1) ∣
        (MvPolynomial.aeval (fun q => (1 + Polynomial.X : Polynomial O) ^ (l ^ e q) - 1)
          (F M x)).coeff w := by sorry
