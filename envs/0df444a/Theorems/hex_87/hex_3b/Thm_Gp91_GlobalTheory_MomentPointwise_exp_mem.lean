-- Prove2me | Theorems.hex_87.hex_3b.Thm_Gp91_GlobalTheory_MomentPointwise_exp_mem
-- name    : Gp91.GlobalTheory.MomentPointwise.exp_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:04:55.633254+00:00
-- url     : https://prove2.me/theorems/873bedd5-2b14-5b14-88a4-cc5f9e855c33
-- title:
--   Moment Pointwise: exp mem
-- statement:
--   The Moment Pointwise construction uses the exp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselCayleySideBound.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselCayleySideBound.lean#L48-L53

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_5c.hex_85.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DerivedActionExpandMatrixUnitsStatement
import Definitions.hex_15.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ExistsLieUnitaryElementSimpleRootImports
import Definitions.hex_36.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasicStatement
import Definitions.hex_da.hex_f8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_FrechetContinuousContinuousOnOrbitHasDerivAtStatement
import Definitions.hex_a2.hex_1d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_SmoothMapsClosureStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f9.hex_37.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselCayleySideBound
import Theorems.hex_dc.hex_3f.Thm_Formalism_FourierDecayAlt_P_B4_exp_mem
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_B6_exp_mem
import Theorems.hex_f9.hex_7d.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_exp_mem
import Theorems.hex_e1.hex_38.Thm_Gp91_GlobalTheory_DerivedAction_exp_mem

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
open Gp91.GlobalTheory Gp91.GlobalTheory.MomentPointwise

theorem Gp91.GlobalTheory.MomentPointwise.exp_mem {k r : ℕ} {X : Mx k r} (hX : PI.UpqRep.InLieHpk k r X) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • X) ∈ GG k r := by sorry
