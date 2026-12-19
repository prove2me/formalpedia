-- Prove2me | Theorems.hex_97.hex_ff.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_dies
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.dies
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:49:43.392282+00:00
-- url     : https://prove2.me/theorems/97ffaf90-284b-53fc-9ff0-03e45246a5f3
-- title:
--   Invariant Submodule Monic Polynomial: dies
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the dies property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/ConjMat.lean#L136-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/ClosedKernelMinors/ConjMat.lean#L136-L189

import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Definitions.hex_12.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LinAlg
import Definitions.hex_46.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_BlkInvVal
import Definitions.hex_4d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PkLaws
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_AdMeas
import Definitions.hex_f1.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_ConjMat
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

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.dies :
    ∀ {K : Type} [Field K] [NumberField K] (F : G1 K (2 + 2) → ℂ), PFun F → ∀ (γ : Gam K (2 + 2)) (r : ℕ), (r = 1 ∨ r = 3 ∨ (r = 2 ∧ γ ∉ ParΓ K 2 2 ∧
        ¬ ∃ δ ∈ PK K, ∃ ξ : unipLattice K (2 + 2) 2, (γ : G1 K (2 + 2)) = δ * w0 K * nn ξ.1)) → ∃ X₀, Dies F r γ X₀ := by sorry
