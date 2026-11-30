-- Prove2me | Theorems.hex_97.hex_7a.Thm_GlobalTheory_InertContent_sum_reps
-- name    : GlobalTheory.InertContent.sum_reps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:23.080122+00:00
-- url     : https://prove2.me/theorems/977acef7-3d3f-507b-98ad-26d7071f3180
-- title:
--   Inert Content: sum reps
-- statement:
--   The Inert Content construction uses the sum reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L14-L24

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof
import Theorems.hex_a0.hex_3a.Thm_GlobalTheory_LevelsOrbits_sum_reps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.InertContent

theorem GlobalTheory.InertContent.sum_reps (P : RF.Par) (Z : Finset P.Pl) (hZ : RF.IsReps P Z) (g : P.Pl → ℝ) :
    ∑ z ∈ Z, ∑ a : ZMod P.d, g (P.pos z a.val) = ∑ z, g z := by sorry
