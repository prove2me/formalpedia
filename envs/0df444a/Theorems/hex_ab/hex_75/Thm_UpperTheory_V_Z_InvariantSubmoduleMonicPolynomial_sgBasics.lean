-- Prove2me | Theorems.hex_ab.hex_75.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_sgBasics
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.sgBasics
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:01:51.107429+00:00
-- url     : https://prove2.me/theorems/ab7535e8-4239-55c2-ad16-2018f5141bd0
-- title:
--   Invariant Submodule Monic Polynomial: sg Basics
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the sg Basics property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/SgBasics.lean#L166-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/BorelHeckeBounds/HeckeShiftSums/SgBasics.lean#L166-L254

import Definitions.hex_a9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_Full
import Definitions.hex_2c.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_HpSpec
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_92.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_SgBasics
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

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
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.K
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.SiegelParabolicBlocks

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.sgBasics :
    ∀ {K : Type} [Field K] [NumberField K] (ω : Set (AdelicGLn.AdelicGL K (2 + 2))), Bor ω → ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ ∀ (ρ : Fin (2 + 2) → ℝ) (z : G1 K (2 + 2)), Sg ω ρ z →
      |HH z - (Module.finrank ℚ K : ℝ) * Real.log (ρ 0 * ρ 1)| ≤ C ∧ |Real.log (ρ 0 * ρ 1 * (ρ 2 * ρ 3))| ≤ C ∧
      ∀ R : ℝ, 1 ≤ R → (∀ i j, ρ i / ρ j ≤ R) → AutomorphicForm.height ((z : G1 K (2 + 2)) : AdelicGLn.AdelicGL K (2 + 2)) ≤ C * R ^ c := by sorry
