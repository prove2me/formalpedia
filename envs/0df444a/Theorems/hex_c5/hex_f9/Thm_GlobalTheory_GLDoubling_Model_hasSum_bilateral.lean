-- Prove2me | Theorems.hex_c5.hex_f9.Thm_GlobalTheory_GLDoubling_Model_hasSum_bilateral
-- name    : GlobalTheory.GLDoubling.Model.hasSum_bilateral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:41.043427+00:00
-- url     : https://prove2.me/theorems/c5f93e01-0950-5710-aa70-8b5934022cdb
-- title:
--   Model: has Sum bilateral
-- statement:
--   The Model construction uses the has Sum bilateral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasSumBilateral.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasSumBilateral.lean#L23-L46

import Mathlib
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasSumBilateral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling Formalism.UG GlobalTheory.GLDoubling
open scoped NNReal Pointwise
open GlobalTheory GlobalTheory.GLDoubling GlobalTheory.GLDoubling.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.GLDoubling.Model.hasSum_bilateral {a Y : ℂ} (ha : a ≠ 0) (h1 : ‖a * Y‖ < 1) (h2 : ‖a⁻¹ * Y‖ < 1) :
    HasSum (fun e : ℤ => Y ^ |e| * a ^ e) ((1 - a * Y)⁻¹ * (1 - a⁻¹ * Y)⁻¹ * (1 - Y ^ 2)) := by sorry
