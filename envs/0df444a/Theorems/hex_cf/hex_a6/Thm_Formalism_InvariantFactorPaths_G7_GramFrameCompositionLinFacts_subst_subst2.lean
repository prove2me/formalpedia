-- Prove2me | Theorems.hex_cf.hex_a6.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_subst_subst2
-- name    : Formalism.InvariantFactorPaths.G7.GramFrameCompositionLinFacts.subst_subst2
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:25:30.033831+00:00
-- url     : https://prove2.me/theorems/cfa60ca2-22f5-4969-8f4b-2457cf8c0f17
-- title:
--   Gram Frame Composition Lin Facts: subst subst2
-- statement:
--   The Gram Frame Composition Lin Facts construction uses the subst subst2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ConstantCoeffLawFirstTwoOfThree.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/ConstantCoeffLawFirstTwoOfThree.lean#L91-L97

import Mathlib
import Definitions.hex_6e.hex_98.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FirstDeriv
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_b8.hex_69.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_ConstantCoeffLawFirstTwoOfThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7.GramFrameCompositionLinFacts
open MvPowerSeries
variable {K : Type} [Field K]

theorem Formalism.InvariantFactorPaths.G7.GramFrameCompositionLinFacts.subst_subst2 {τ κ : Type} {b : τ → MvPowerSeries κ K} (hb : HasSubst b)
    {u v : MvPowerSeries τ K} (h : HasSubst ![u, v]) (H : MvPowerSeries (Fin 2) K) :
    subst b (subst ![u, v] H) = subst ![subst b u, subst b v] H := by sorry
