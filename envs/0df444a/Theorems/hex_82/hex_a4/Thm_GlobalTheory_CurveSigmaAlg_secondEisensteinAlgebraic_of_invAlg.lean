-- Prove2me | Theorems.hex_82.hex_a4.Thm_GlobalTheory_CurveSigmaAlg_secondEisensteinAlgebraic_of_invAlg
-- name    : GlobalTheory.CurveSigmaAlg.secondEisensteinAlgebraic_of_invAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:20:38.646575+00:00
-- url     : https://prove2.me/theorems/82a45ef8-70cb-56a2-bbfd-43805f04e0b7
-- title:
--   Curve Sigma Alg: second Eisenstein Algebraic of inv Alg
-- statement:
--   The Curve Sigma Alg construction uses the second Eisenstein Algebraic of inv Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CurveLatticeSigmaTwoAlgebraicOfInvariantsAlgebra.lean#L27-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CurveLatticeSigmaTwoAlgebraicOfInvariantsAlgebra.lean#L27-L57

import Mathlib
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTranscendental
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveLatticeSigmaTwoAlgebraicOfInvariantsAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveSigmaAlg
open NumberField Formalism.BasicNotions GlobalTheory.IsogConst

theorem GlobalTheory.CurveSigmaAlg.secondEisensteinAlgebraic_of_invAlg : Formalism.L2.KerInert.Sigma.InvAlg → Formalism.L2.KerInert.Sigma.SecondEisensteinAlgebraic := by sorry
