-- Prove2me | Theorems.hex_ac.hex_76.Thm_Formalism_InvariantFactorPaths_G7_degLE_minor_col
-- name    : Formalism.InvariantFactorPaths.G7.degLE_minor_col
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:30:05.646346+00:00
-- url     : https://prove2.me/theorems/ac769ab4-ba3f-4c1b-b6a5-9772a5e2539e
-- title:
--   G7: deg LE minor col
-- statement:
--   The G7 construction uses the deg LE minor col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean#L638-L669
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/UniformThetaSubstitution/FrobeniusLiftNorms/FinsuppStepInduction.lean#L638-L669

import Mathlib
import Definitions.hex_e8.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementAB
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_7a.hex_0f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BiHomSum
import Definitions.hex_a3.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DegLESum
import Definitions.hex_a9.hex_33.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_FinsuppStepInduction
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
open Formalism.DworkPowerSeriesWeights (jetPair)
variable {K σ κ : Type} [Field K] [DecidableEq σ] [Fintype κ]
variable {r0 r1 l : ℕ} (s : σ) (T : Fin l → Fin r0 → K) (I : Fin l → Fin r1) (pos : κ → σ)
  (ξ : κ → Fin r0 → K) (col : κ → Fin r1)

theorem Formalism.InvariantFactorPaths.G7.degLE_minor_col (hI : Function.Injective I) (S : Finset κ) (J : Finset (Fin r1))
    (hS : ∀ k ∈ S, pos k = s → col k ∈ J) :
    degLE S ((univ.image I) ∩ J).card
      (shiftPoly (fun k => colDir (pos k) (ξ k) (col k)) (minorAt s T I)) := by sorry
