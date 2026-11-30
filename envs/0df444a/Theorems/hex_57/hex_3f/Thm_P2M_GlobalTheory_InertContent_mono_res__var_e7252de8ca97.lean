-- Prove2me | Theorems.hex_57.hex_3f.Thm_P2M_GlobalTheory_InertContent_mono_res__var_e7252de8ca97
-- name    : P2M_GlobalTheory_InertContent_mono_res__var_e7252de8ca97
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:12:02.784723+00:00
-- url     : https://prove2.me/theorems/573f1b86-481b-5d8f-b98e-e36f9e8d8619
-- title:
--   P2 M Global Theory Inert Content mono res  var e7252de8ca97: P2 M Global Theory Inert Content mono res  var e7252de8ca97
-- statement:
--   The P2 M Global Theory Inert Content mono res  var e7252de8ca97 construction uses the P2 M Global Theory Inert Content mono res  var e7252de8ca97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InertPrimeDepthContentBoundProof.lean#L39-L43

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof
import Theorems.hex_67.hex_b0.Thm_P2M_GlobalTheory_MinorShiftJet_mono_res__var_7bea793731d9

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

theorem P2M_GlobalTheory_InertContent_mono_res__var_e7252de8ca97 (l n : ℕ) {i j : ℕ} (h : i ≤ j) : S0 l i n ≤ S0 l j n := by sorry

alias «GlobalTheory».«InertContent».«mono_resι_var» := P2M_GlobalTheory_InertContent_mono_res__var_e7252de8ca97
