-- Prove2me | Theorems.hex_86.hex_e9.Thm_GlobalTheory_GLDoubling_Model_act_one
-- name    : GlobalTheory.GLDoubling.Model.act_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:38:26.440473+00:00
-- url     : https://prove2.me/theorems/86e9f364-7e48-5575-9c00-584a0d724451
-- title:
--   Model: act one
-- statement:
--   The Model construction uses the act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasSumBilateral.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HasSumBilateral.lean#L50-L63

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.GLDoubling.Model.act_one {π : Representation ℂ (GL (Fin 1) k) V} {a : Fin 1 → ℂˣ} (ha : HasSatake π a) (y : kˣ) (v : V) :
    π (diagT k (Fin 1) fun _ => y) v = (unrChar k (a 0) y : ℂ) • v := by sorry
