-- Prove2me | Theorems.hex_9c.hex_57.Thm_GlobalTheory_OrbitPlan_exists_good
-- name    : GlobalTheory.OrbitPlan.exists_good
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:49.427437+00:00
-- url     : https://prove2.me/theorems/9c5705bc-697d-5da4-9f09-5a67bcafac3d
-- title:
--   Orbit Plan: exists good
-- statement:
--   The Orbit Plan construction uses the exists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OrbitSumFiftyOne.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/OrbitSumFiftyOne.lean#L13-L26

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DropLevelsBasic
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulFlowValLe
import Definitions.hex_ab.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ParametersSmallBoundStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OrbitSumFiftyOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.OrbitPlan

theorem GlobalTheory.OrbitPlan.exists_good {S : ℕ} {G : Set ℕ} (h : Windows S G) {r : ℝ} (hr : 0 ≤ r) :
    ∃ y ∈ G, (y : ℝ) ≤ r ∧ r - y ≤ S := by sorry
