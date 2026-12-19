-- Prove2me | Theorems.hex_d9.hex_f1.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_theta_eq
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.theta_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:39:16.42925+00:00
-- url     : https://prove2.me/theorems/d9f17d44-a6e1-5320-a6af-225c0947649b
-- title:
--   Invariant Submodule Monic Polynomial: theta eq
-- statement:
--   The Invariant Submodule Monic Polynomial construction uses the theta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/UnipotentBlockPairs.lean#L51-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/UnipotentBlockMatrices/UnipotentBlockPairs.lean#L51-L51

import Definitions.hex_6c.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_TruncatedCuspIrreducibility_IsOrthogonalProjectionTwoLines
import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_de.hex_cc.Def_GroundTheory_AutomorphicForms_HaarSK
import Definitions.hex_5b.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_UnipotentBlockPairs
import Theorems.hex_ea.hex_aa.Thm_GroundTheory_Automorphic_Whittaker_theta_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {K : Type} [Field K] [NumberField K]

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.theta_eq (β : ℝ → ℂ) (f : G1 K (2 + 2) → ℂ) : theta β f = th (bf β f) := by sorry
