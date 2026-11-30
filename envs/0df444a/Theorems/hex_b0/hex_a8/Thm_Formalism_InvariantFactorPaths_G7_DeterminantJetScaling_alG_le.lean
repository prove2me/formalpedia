-- Prove2me | Theorems.hex_b0.hex_a8.Thm_Formalism_InvariantFactorPaths_G7_DeterminantJetScaling_alG_le
-- name    : Formalism.InvariantFactorPaths.G7.DeterminantJetScaling.alG_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:27:15.923641+00:00
-- url     : https://prove2.me/theorems/b0a85edc-d409-4177-ae5c-ce5516100334
-- title:
--   Determinant Jet Scaling: al G le
-- statement:
--   The Determinant Jet Scaling construction uses the al G le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EKernel.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/EKernel.lean#L65-L74

import Mathlib
import Definitions.hex_8c.hex_40.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementH
import Definitions.hex_b7.hex_2e.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EJoint
import Definitions.hex_a5.hex_0f.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartB
import Definitions.hex_bc.hex_8e.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EKernel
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
open Formalism.DworkPowerSeriesWeights (Integral frameJet jetPairPoly minorProd mfact)
open Formalism.GrowthSums (gamP rhoP gainG excessGain)
open Formalism.InvariantFactorPaths.G7.DeterminantJetScaling

theorem Formalism.InvariantFactorPaths.G7.DeterminantJetScaling.alG_le {ν : ℕ} (TT : Finset (ZMod (2 * ν))) (colN : ZMod (2 * ν) → ℕ)
    (hts : ∀ s, Fin (colN s) → ℕ) (s : ZMod (2 * ν)) : alG TT colN hts s ≤ ∑ c, hts s c := by sorry
