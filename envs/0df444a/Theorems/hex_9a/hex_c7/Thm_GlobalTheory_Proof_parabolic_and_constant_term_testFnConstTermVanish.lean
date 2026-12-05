-- Prove2me | Theorems.hex_9a.hex_c7.Thm_GlobalTheory_Proof_parabolic_and_constant_term_testFnConstTermVanish
-- name    : GlobalTheory.Proof.parabolic_and_constant_term.testFnConstTermVanish
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:36:59.350243+00:00
-- url     : https://prove2.me/theorems/9ac75e58-a539-525e-8a04-115ffdf2ab62
-- title:
--   parabolic and constant term: test Fn Const Term Vanish
-- statement:
--   The parabolic and constant term construction uses the test Fn Const Term Vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicAndConstantTerm.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicAndConstantTerm.lean#L64-L84

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_87.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotallyIsotropicDimBoundsOddRankStatement
import Definitions.hex_69.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicStabilizerSplitPlaceInConjParabolicsStatement
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentUnipotentIntegralVanishSplitPlaceStatement
import Definitions.hex_22.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentIntegralsPureTensorVanishOfLocalStatement
import Definitions.hex_3c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicAndConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.parabolic_and_constant_term

theorem GlobalTheory.Proof.parabolic_and_constant_term.testFnConstTermVanish : TestFnConstTermVanish := by sorry
