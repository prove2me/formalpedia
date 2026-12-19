-- Prove2me | Theorems.hex_8d.hex_53.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_pmLaws
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.pmLaws
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:50:49.218697+00:00
-- url     : https://prove2.me/theorems/8d530bd8-3ab2-542f-9073-1b7b2d640d21
-- title:
--   Invariant Submodule Monic Polynomial: pm Laws
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the pm Laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/PmLaws.lean#L181-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/PmLaws.lean#L181-L210

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_e3.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_UnipBlocks
import Definitions.hex_4d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PkLaws
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_AdMeas
import Definitions.hex_01.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PmLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.pmLaws :
    ∀ {K : Type} [Field K] [NumberField K] (μ₂ : Measure (G1 K 2)) [μ₂.IsHaarMeasure] (κ : Measure (KG K (2 + 2))) [κ.IsHaarMeasure], (∀ (τ₁ τ₂ ρ₁ ρ₂ : Submodule ℂ (L2 μ₂)) (f f' : G1 K (2 + 2) → ℂ), SFun f → SFun f' → Slices τ₁ τ₂ f → Slices ρ₁ ρ₂ f' → ∀ x y,
        (τ₁ ⟂ ρ₁ → pm μ₂ f f' x y = 0) ∧ (τ₁ ⟂ ρ₂ → pw μ₂ f f' x y = 0)) ∧
      (∀ f f' f'' : G1 K (2 + 2) → ℂ, SFun f → SFun f' → SFun f'' → ∀ a : ℂ,
        ∫ k : KG K (2 + 2), pm μ₂ f (a • f' + f'') k k ∂κ = a * ∫ k : KG K (2 + 2), pm μ₂ f f' k k ∂κ + ∫ k : KG K (2 + 2), pm μ₂ f f'' k k ∂κ ∧
        conj (∫ k : KG K (2 + 2), pm μ₂ f f' k k ∂κ) = ∫ k : KG K (2 + 2), pm μ₂ f' f k k ∂κ) ∧
      (∀ f : G1 K (2 + 2) → ℂ, SFun f → f ≠ 0 → 0 < (∫ k : KG K (2 + 2), pm μ₂ f f k k ∂κ).re) ∧
      ∀ f f' : G1 K (2 + 2) → ℂ, SFun f → SFun f' → Continuous (fun p : G1 K (2 + 2) × G1 K (2 + 2) => pw μ₂ f f' p.1 p.2) ∧ ∃ C : ℝ, ∀ x y, ‖pw μ₂ f f' x y‖ ≤ C := by sorry
