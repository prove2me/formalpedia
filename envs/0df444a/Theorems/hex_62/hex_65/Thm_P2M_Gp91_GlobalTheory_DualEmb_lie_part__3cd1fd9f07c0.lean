-- Prove2me | Theorems.hex_62.hex_65.Thm_P2M_Gp91_GlobalTheory_DualEmb_lie_part__3cd1fd9f07c0
-- name    : P2M_Gp91_GlobalTheory_DualEmb_lie_part__3cd1fd9f07c0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T14:15:09.943059+00:00
-- url     : https://prove2.me/theorems/62655759-4fc8-56ac-8160-eee95618c2b2
-- title:
--   P2 M Gp91 Global Theory Dual Emb lie part  3cd1fd9f07c0: P2 M Gp91 Global Theory Dual Emb lie part  3cd1fd9f07c0
-- statement:
--   The P2 M Gp91 Global Theory Dual Emb lie part  3cd1fd9f07c0 construction uses the P2 M Gp91 Global Theory Dual Emb lie part  3cd1fd9f07c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/DualTensorCapelliIntertwine.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/DualTensorCapelliIntertwine.lean#L60-L66

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_60.hex_db.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionDiscreteSeriesProperties
import Definitions.hex_97.hex_f5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrechetContinuousContinuousOnOrbitHasDerivAt
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_94.hex_2a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DualTensorCapelliIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.DualEmb
open PI.UpqRep GlobalTheory.DerivedAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem P2M_Gp91_GlobalTheory_DualEmb_lie_part__3cd1fd9f07c0 (Y : Mx k r) :
    InLieHpk k r ((1 / 2 : ℂ) • (Y + -(Formalism.QuantumDeterminants.Hpk k r * Yᴴ * Formalism.QuantumDeterminants.Hpk k r))) := by sorry

alias «Gp91».«GlobalTheory».«DualEmb».«lie_part₁» := P2M_Gp91_GlobalTheory_DualEmb_lie_part__3cd1fd9f07c0
